import P.WeightedIrreducibilityBounds_M28334
import P.LocalCongruenceOfIntertwining_M56834
import P.ExistsColumnChoiceForDetProduct_M60792

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.HomogeneousFieldForms
open Matrix Complex SiegelGeometry is_admissible_matrix.PointedDifferentialAlgebra
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds integral_differential_tensor_lattice)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData intermediate_field_relation_hypothesis Le projective_realization_bound exists_bounded_homogeneous_matrix)
open is_admissible_matrix.B (period_lattice_transform local_congruence_of_intertwining mem_zero_locus_iff siegel_lattice_integrality projective_line_zero_count)

variable {g r M : ℕ}

theorem exists_extension_finrank_le (k : Equ_100) [FiniteDimensional ℚ k] {n : ℕ} (n0 : 0 < n) {x : ℂ} (h : x ^ n ∈ k) : ∃ K : Equ_100,
    FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * n ∧ x ∈ K := by
  have hp := Polynomial.monic_X_pow_sub_C (⟨_, h⟩ : k) n0.ne'
  have hr : Polynomial.aeval x (Polynomial.X ^ n - Polynomial.C (⟨_, h⟩ : k)) = 0 := by simp
  have hi : IsIntegral k x := ⟨_, hp, hr⟩
  haveI := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨(IntermediateField.adjoin k {x}).restrictScalars ℚ,
    Module.Finite.trans (R := ℚ) k (IntermediateField.adjoin k {x}),
    fun y hy => (IntermediateField.adjoin k {x}).algebraMap_mem ⟨y, hy⟩,
    (Module.finrank_mul_finrank ℚ k (IntermediateField.adjoin k {x})).ge.trans (Nat.mul_le_mul_left _ ?_),
    IntermediateField.mem_adjoin_simple_self k x⟩
  rw [IntermediateField.adjoin.finrank hi]
  exact (Polynomial.natDegree_le_natDegree (minpoly.min k x hp hr)).trans Polynomial.natDegree_X_pow_sub_C.le

theorem value_direct_sum_ge_log_card {ι : Type} (k : Equ_100) [FiniteDimensional ℚ k] (γ : ι → ℂ) (N : ℕ)
    (h : ∀ i (K : Equ_100), FiniteDimensional ℚ K → k ≤ K → ∃ K' : Equ_100, FiniteDimensional ℚ K' ∧ K ≤ K' ∧
      Module.finrank ℚ K' ≤ Module.finrank ℚ K * N ∧ γ i ∈ K') (s : Finset ι) : ∃ K : Equ_100, FiniteDimensional ℚ K ∧
      k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * N ^ s.card ∧ ∀ i ∈ s, γ i ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨k, inferInstance, le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨K, f, l, d, m⟩ := ih
    obtain ⟨K', f', l', d', m'⟩ := h a K f l
    refine ⟨K', f', l.trans l', ?_, fun i hi => (Finset.mem_insert.1 hi).elim (fun e => e ▸ m') fun h => l' (m i h)⟩
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← mul_assoc]
    exact d'.trans (Nat.mul_le_mul_right _ d)

section
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem functional_sub_le_of_replacement (h1 : intermediate_field_relation_hypothesis) {x : κ → ℂ} {y : κ' → ℂ} (hy : NaturalScalarFamilyCondition y) (x0 : x ≠ 0) {s : ℂ} (s0 : s ≠ 0)
    (h : ∀ i, ∃ j, s * x i = y j) : NaturalScalarFamilyCondition x ∧ complex_vector_height x ≤ complex_vector_height y := by
  have l : Le 0 (s • x) y := fun Γ _ ν t _ => by
    rw [pow_zero, one_mul]
    exact Finset.sup_le fun i _ => by
      obtain ⟨j, e⟩ := h i
      rw [Pi.smul_apply, smul_eq_mul, e]
      exact Finset.le_sup (f := fun j => ν (y j)) (Finset.mem_univ j)
  obtain ⟨a, b⟩ := (h1.1 _ _ _ _ _ l).2 hy (smul_ne_zero s0 x0)
  have c := (h1.2.1 _ _ a).1 _ (inv_ne_zero s0)
  rw [inv_smul_smul₀ s0] at c
  exact ⟨c.1, by rw [c.2]; simpa using b⟩

theorem is_algebraic_of_mul_le_span_pow (h0 : integral_differential_tensor_lattice) {k : Equ_100} [FiniteDimensional ℚ k] {x : κ → ℂ} (h : ArithmeticProjectorData k x) (x0 : x ≠ 0) : NaturalScalarFamilyCondition x :=
  (h0.1 κ x).2.1.2 ⟨x0, fun i j => (IsAlgebraic.of_finite ℚ (⟨_, h i j⟩ : k)).algHom k.val⟩

theorem complex_vector_height_nonneg_1 (h0 : integral_differential_tensor_lattice) {x : κ → ℂ} (h : NaturalScalarFamilyCondition x) : 0 ≤ complex_vector_height x :=
  let ⟨t, ht⟩ := h; ((h0.1 κ x).1 t ht).1 ▸ ((h0.1 κ x).1 t ht).2

theorem semilinear_degree_transfer (h1 : intermediate_field_relation_hypothesis) {ι : Type} {x : κ → ℂ} (hx : NaturalScalarFamilyCondition x) (x0 : x ≠ 0) {γ : ι → ℂ} {H : ℝ}
    (hγ : ∀ p, NaturalScalarFamilyCondition ![1, γ p] ∧ complex_vector_height ![1, γ p] ≤ H) {e : ι → κ → ℂ} (e0 : ∀ p i, e p i ≠ 0)
    (he : ∀ p i, ∃ b, e p i = ![1, γ p] b) (s : Finset ι) :
    NaturalScalarFamilyCondition (fun i => x i * ∏ p ∈ s, e p i) ∧ complex_vector_height (fun i => x i * ∏ p ∈ s, e p i) ≤ complex_vector_height x + s.card * H := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert a s ha ih =>
    obtain ⟨i₀, h0⟩ := Function.ne_iff.1 x0
    obtain ⟨p1, p2⟩ := h1.2.2 _ _ _ _ ih.1 (hγ a).1
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := functional_sub_le_of_replacement h1 (x := fun i => x i * ∏ p ∈ insert a s, e p i) p1 (Function.ne_iff.2
      ⟨i₀, mul_ne_zero h0 (Finset.prod_ne_zero_iff.2 fun p _ => e0 p i₀)⟩) one_ne_zero fun i => by
        obtain ⟨b, hb⟩ := he a i
        exact ⟨(i, b), by rw [one_mul, Finset.prod_insert ha, hb, mul_comm (![1, γ a] b), mul_assoc]⟩
    refine ⟨bracket_quadratic_form_le, definable_formula_exists_arrays.trans ?_⟩
    rw [p2, Finset.card_insert_of_notMem ha]
    push_cast
    linarith [ih.2, (hγ a).2]

end

theorem shift (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {S : WittCoordinateLift r} (hS : S.IsSymm) :
    T + idempotent_glue_mul g S ∈ theta_coordinate_value_pow_four_transform g r ∧ local_component_lifting (T + idempotent_glue_mul g S) = local_component_lifting T ∧ elliptic_quotient_parameter (T + idempotent_glue_mul g S) = elliptic_quotient_parameter T ∧
      is_semisimple_ad_of_commuting (T + idempotent_glue_mul g S) = is_semisimple_ad_of_commuting T + S ∧ ∀ k : is_admissible_complex_matrix g r M, co M (T + idempotent_glue_mul g S) k = co M T k * ex (period_lattice_transform S k.1 / 2) := by
  obtain ⟨-, a2, -, le_one_sub_inv_mul⟩ := (ad_cube_apply_eq_ad_apply g r).1 T hT
  obtain ⟨evr_100, blm_100, def_100, par_102, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T) _ (a2.add hS)
  rw [le_one_sub_inv_mul]
  refine ⟨evr_100, blm_100, def_100, par_102, fun ⟨o, c⟩ => ?_⟩
  rw [B.coordinate_eval_formula evr_100, B.coordinate_eval_formula hT, blm_100, def_100, par_102, B.period_lattice_transform_add, add_div, B.determinant_product_equations_add, mul_assoc]

theorem exists_symmetric_period_matrix (t : analytic_index_space r → ℂ) (h : t none = 0) : ∃ S : WittCoordinateLift r, S.IsSymm ∧ ∀ o, period_lattice_transform S o = t o := by
  obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ : ∃ S : WittCoordinateLift r, S.IsSymm ∧ (∀ i, S i i = t (B.coefficient_bound_of_algebraic_independence i)) ∧ ∀ i j (h : i < j),
      S i j = (t (some ⟨(i, j), h.le⟩) - (t (B.coefficient_bound_of_algebraic_independence i) + t (B.coefficient_bound_of_algebraic_independence j))) / 2 := by
    refine ⟨Matrix.of fun i j => if i = j then t (B.coefficient_bound_of_algebraic_independence i) else
      (t (some ⟨(min i j, max i j), min_le_max⟩) - (t (B.coefficient_bound_of_algebraic_independence i) + t (B.coefficient_bound_of_algebraic_independence j))) / 2, IsSymm.ext fun i j => ?_,
      fun i => if_pos rfl, fun i j h => ?_⟩
    · by_cases e : i = j
      · rw [e]
      · simp only [Matrix.of_apply, if_neg e, if_neg (Ne.symm e), min_comm j i, max_comm j i, add_comm (t (B.coefficient_bound_of_algebraic_independence j))]
    · simp only [Matrix.of_apply, if_neg h.ne, min_eq_left h.le, max_eq_right h.le]
  refine ⟨S, s1, ?_⟩
  rintro (_ | ⟨⟨i, j⟩, h'⟩)
  · simp [period_lattice_transform, h, dotProduct, siegel_lattice_integrality, local_congruence_of_intertwining, projective_line_zero_count, mem_zero_locus_iff]
  rcases h'.eq_or_lt with e | e
  · obtain rfl : i = j := e
    exact Eq.trans (by simp [period_lattice_transform, show siegel_lattice_integrality (local_congruence_of_intertwining (some ⟨(i, i), h'⟩)) = _ from B.coordinate_transform_single i]) (s2 i)
  · have e' : i < j := e
    have : siegel_lattice_integrality (local_congruence_of_intertwining (some ⟨(i, j), h'⟩)) = Pi.single i 1 + Pi.single j 1 := by
      funext k
      by_cases a : k = i
      · simp [siegel_lattice_integrality, local_congruence_of_intertwining, projective_line_zero_count, mem_zero_locus_iff, a, e'.ne]
      · by_cases b : k = j
        · simp [siegel_lattice_integrality, local_congruence_of_intertwining, projective_line_zero_count, mem_zero_locus_iff, b, e'.ne']
        · simp [siegel_lattice_integrality, local_congruence_of_intertwining, projective_line_zero_count, mem_zero_locus_iff, a, b]
    have h2 : period_lattice_transform S (some ⟨(i, j), h'⟩) = S i i + S j i + (S i j + S j j) := by simp [period_lattice_transform, this, mulVec_add, add_dotProduct]
    rw [h2, s1.apply i j, s2, s2, mul_vec_eq_zero_of_det_ne_zero i j e']
    ring

theorem matrix_subspace_criterion : matrix_subspace_hypothesis := by
  intro X h0 h1 mul_vec_eq_zero_iff_of_intertwining hds beta g₁
  obtain ⟨M₀, p0, hb⟩ := beta g₁
  refine ⟨2 * M₀, by omega, fun M hM hd g₀ r => ?_⟩
  obtain ⟨c₂, hb⟩ := hb M hM ((dvd_mul_left _ _).trans hd) r
  obtain ⟨c₁, ho⟩ := mul_vec_eq_zero_iff_of_intertwining r
  have ad_cube_apply_eq_ad_apply := X.scaled_det_eq_of_mem_span.2.2.1
  have eva_108 : ∀ {g : ℕ}, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ o, ∃ c, co M T (o, c) ≠ 0 := fun {g} T hT o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.b.1 g M hM ((dvd_mul_right _ _).trans hd) (local_component_lifting T) hT.2).1 (elliptic_quotient_parameter T *ᵥ local_congruence_of_intertwining o))
    exact ⟨i, by rw [B.coordinate_eval_formula hT]; exact mul_ne_zero hi (B.ex_pow_succ_ne_zero _)⟩
  have form_nonneg_of_mem : ∀ {g : ℕ}, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, co M T ≠ 0 := fun T hT =>
    let ⟨c, h⟩ := eva_108 T hT none; Function.ne_iff.2 ⟨_, h⟩
  obtain ⟨a, complex_linear_part_basis⟩ : ∃ a, a = (c₁ + 2) * c₂ := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ A, A = 1 + r * r * (Fintype.card (is_admissible_complex_matrix g₁ r M) * Fintype.card (is_admissible_complex_matrix (g₀ + g₁) r M) + 1) := ⟨_, rfl⟩
  refine ⟨(a + (1 + c₁ + a)) * (r * r) + (A + a),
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
