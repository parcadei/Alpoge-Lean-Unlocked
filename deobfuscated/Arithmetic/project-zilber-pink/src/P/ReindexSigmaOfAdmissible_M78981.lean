import P.FgAdjoinAndIsTranscendenceBasis_M32178

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.analytic_matrix_data
open Matrix Filter Topology SiegelGeometry.Count_1 MvPolynomial

variable {g r K : ℕ}

def eva_110 (M : ℕ) (transfer_of_algebraic_independent_images : Fin g → ℤ) (m : Fin r → ℤ) (n : Fin g → ℤ) : Fin (g + r) → ℂ :=
  Fin.addCases (fun i => (n i : ℂ) - transfer_of_algebraic_independent_images i / M) fun j => (m j : ℂ)

def analytic_level_condition (M : ℕ) (φ : IteratedIdealBounds (g + r) → ℂ) : Prop :=
  ∃ (transfer_of_algebraic_independent_images : Fin g → ℤ) (m : Fin r → ℤ) (co : (Fin g → ℤ) → ℂ), (∀ j, m j = 0 ∨ m j = 1) ∧ (∀ n, ‖co n‖ ≤ 1) ∧
    ∀ T, φ T = ∑' n, co n * Complex.exp (2 * Real.pi * Complex.I * ((eva_110 M transfer_of_algebraic_independent_images m n ⬝ᵥ T *ᵥ eva_110 M transfer_of_algebraic_independent_images m n) / 2))

theorem exists_bounded_fourier_series (ha : analytic_at_of_summable_monomial_majorant) (M : ℕ) (hM : 0 < M) (w : Fin K → Fin (g + r) → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) (transfer_of_algebraic_independent_images : Fin g → ℤ) (m : Fin r → ℤ) (co : (Fin g → ℤ) → ℂ)
    (co_mul_vec_eq_map_of_real_mul_vec : ∀ n, ‖co n‖ ≤ 1) (c : ℝ) (hc : 0 < c) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (matrix_intertwines_complexification ζ) = ∑' n, co n * Complex.exp
      (2 * Real.pi * Complex.I * ((eva_110 M transfer_of_algebraic_independent_images m n ⬝ᵥ local_component_lifting w ζ *ᵥ eva_110 M transfer_of_algebraic_independent_images m n) / 2))) ∧
      ∀ q ∈ closure (matrix_intertwines_complexification '' {ζ | wit_100 c (local_component_lifting w ζ)}), AnalyticAt ℂ F q := by
  classical
  obtain ⟨F, h1, h2⟩ := IndependentResidueFamily.pow_dvd_of_mem_sup_span ha M hM w hw (Fin.addCases transfer_of_algebraic_independent_images fun _ => 0)
    (fun n => if (fun j => n (Fin.natAdd g j)) = m then co fun i => n (Fin.castAdd r i) else 0)
    (fun n => by split_ifs; exacts [co_mul_vec_eq_map_of_real_mul_vec _, by simp]) c hc
  refine ⟨F, fun ζ => (h1 ζ).trans ?_, h2⟩
  have inj : Function.Injective fun n : Fin g → ℤ => (Fin.addCases n m : Fin (g + r) → ℤ) := fun n n' e =>
    funext fun i => by simpa using congrFun e (Fin.castAdd r i)
  rw [← inj.tsum_eq]
  · refine tsum_congr fun n => ?_
    have : (fun a => (((Fin.addCases n m : Fin (g + r) → ℤ) a : ℤ) : ℂ) -
        ((Fin.addCases transfer_of_algebraic_independent_images fun _ => 0 : Fin (g + r) → ℤ) a : ℤ) / M) = eva_110 M transfer_of_algebraic_independent_images m n := by
      funext a
      induction a using Fin.addCases <;> simp [eva_110]
    rw [this]
    simp
  · intro n hn
    have : (fun j => n (Fin.natAdd g j)) = m := by
      by_contra k
      exact hn (by simp [k])
    refine ⟨fun i => n (Fin.castAdd r i), funext fun a => ?_⟩
    induction a using Fin.addCases <;> simp [← this]

def reindex_sigma_of_admissible (K : ℕ) (p : Fin r × Fin r) : Fin (K + r * r) := Fin.natAdd K (finProdFinEquiv p)
def exists_combined_theta_data (b : Bool) : ℤ := cond b 1 (-1)
def characteristic_locus (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : IteratedIdealBounds r :=
  Matrix.of fun a b => (exists_combined_theta_data (s (a, b)) : ℂ) * ζ (reindex_sigma_of_admissible K (a, b))
def exists_local_analytic_test (ζ : Fin (K + r * r) → ℂ) : Fin K → ℂ := fun j => ζ (Fin.castAdd _ j)
def NondegenerateAdjointRepresentation (w : Fin K → Fin (g + r) → ℤ) (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : IteratedIdealBounds (g + r) :=
  local_component_lifting w (exists_local_analytic_test ζ) + common_zero_iff_of_span_eq g (characteristic_locus s ζ + (characteristic_locus s ζ)ᵀ)
def weighted_complex_coordinate_condition (k : ℕ) (w : Fin K → Fin (g + r) → ℤ) (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : Prop :=
  (∀ i j, local_component_lifting w (exists_local_analytic_test ζ) (Fin.natAdd g i) (Fin.natAdd g j) = if i = j then scaled_from_cols_weight_le k (local_component_lifting w (exists_local_analytic_test ζ)) else 0) ∧
    (characteristic_locus s ζ).IsSymm

theorem theta_matrix_mul_self (b : Bool) : (exists_combined_theta_data b : ℂ) * exists_combined_theta_data b = 1 := by cases b <;> simp [exists_combined_theta_data]

theorem local_component_coordinate_condition (w : Fin K → Fin (g + r) → ℤ) (a b : Fin (g + r)) :
    analytic_function_condition_2 fun ζ : Fin (K + r * r) → ℂ => local_component_lifting w (exists_local_analytic_test ζ) a b := by
  have := analytic_finset_sum Finset.univ _ fun j => (coordinate_function_condition_1 (K := K + r * r) (Fin.castAdd _ j)).mul (w j a * w j b)
  simpa [local_component_lifting, exists_local_analytic_test, mul_comm] using this

theorem characteristic_locus_coordinate_condition (s : Fin r × Fin r → Bool) (a b : Fin r) : analytic_function_condition_2 fun ζ : Fin (K + r * r) → ℂ => characteristic_locus s ζ a b :=
  (coordinate_function_condition_1 _).mul _

theorem lattice_vector_bound_of_injective (h0 : analytic_polynomial_comparison_1) (ha : analytic_at_of_summable_monomial_majorant) (M : ℕ) (hM : 0 < M) (δ : ℕ) (ι L κ β : Type) [Fintype ι] [Fintype L]
    [Fintype κ] [Fintype β] {α : Type} [Fintype α] (θ : IteratedIdealBounds (g + r) → α → ℂ) (hθ : ∀ k, analytic_level_condition M fun T => θ T k)
    {ε : ℝ} (hε : 0 < ε) (w : Fin K → Fin (g + r) → ℤ) (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a)
    (hi : Function.Injective (local_component_lifting w)) (s : Fin r × Fin r → Bool) (k : ℕ) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    prime_transform_condition δ ι L κ β θ ε (NondegenerateAdjointRepresentation w s '' {ζ | weighted_complex_coordinate_condition k w s ζ ∧ wit_100 c (local_component_lifting w (exists_local_analytic_test ζ)) ∧
      ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ B}) := by
  have l1 : ∀ p : Fin (g + r) × Fin (g + r), analytic_function_condition_2 fun ζ => zpow_mul_mem_padic_int_iff (NondegenerateAdjointRepresentation w s ζ) p := by
    rintro ⟨a, b⟩
    refine (local_component_coordinate_condition w a b).add (ψ := fun ζ => common_zero_iff_of_span_eq g (characteristic_locus s ζ + (characteristic_locus s ζ)ᵀ) a b) ?_
    induction a using Fin.addCases with
    | left a => simpa only [leading_block_row_zero] using zero_function_condition
    | right i =>
      induction b using Fin.addCases with
      | left b => simpa only [leading_block_column_zero] using zero_function_condition
      | right j =>
        simp only [embedded_lower_block_apply]
        exact (characteristic_locus_coordinate_condition s i j).add (characteristic_locus_coordinate_condition s j i)
  choose SeparatingRingProjections hB using l1
  choose C1 integral_finset using fun p : Fin r × Fin r => (local_component_coordinate_condition w (Fin.natAdd g p.1) (Fin.natAdd g p.2)).fg_adjoin_and_is_transcendence_basis
    ((analytic_finset_sum Finset.univ _ fun a : Fin g => local_component_coordinate_condition w (Fin.castAdd r a) (Fin.castAdd r a)).mul
      (if p.1 = p.2 then k else 0))
  choose card_common_zeros_le_of_not_dvd finite_group_eq using fun p : Fin r × Fin r => (characteristic_locus_coordinate_condition (K := K) s p.2 p.1).fg_adjoin_and_is_transcendence_basis (characteristic_locus_coordinate_condition s p.1 p.2)
  have con : ∀ ζ, polynomial_expression_bound_map_of_monomials (Sum.elim C1 card_common_zeros_le_of_not_dvd) ζ =
      Sum.elim (fun p : Fin r × Fin r => if p.1 = p.2 then k * Complex.I else 0) 0 ↔ weighted_complex_coordinate_condition k w s ζ := by
    intro ζ
    rw [funext_iff, Sum.forall, weighted_complex_coordinate_condition, Matrix.IsSymm.ext_iff, Prod.forall, Prod.forall]
    refine and_congr (forall₂_congr fun i j => ?_) (forall₂_congr fun i j => ?_)
    · simp only [polynomial_expression_bound_map_of_monomials, Sum.elim_inl, ← integral_finset, scaled_from_cols_weight_le]
      split_ifs
      · push_cast
        constructor <;> intro h <;> linear_combination h
      · simp
    · simp only [polynomial_expression_bound_map_of_monomials, Sum.elim_inr, ← finite_group_eq, Pi.zero_apply, sub_eq_zero]
  have auxiliary_polynomial_substitution_1 : ∀ ζ, (NondegenerateAdjointRepresentation w s ζ).IsSymm := fun ζ => by
    refine (local_lift_symmetric _ _).add (Matrix.IsSymm.ext fun a b => ?_)
    induction a using Fin.addCases with
    | left a => rw [leading_block_row_zero, leading_block_column_zero]
    | right i =>
      induction b using Fin.addCases with
      | left b => rw [leading_block_row_zero, leading_block_column_zero]
      | right j => simp [embedded_lower_block_apply, add_comm]
  refine indexed_matrix_family_bound h0 δ L κ β θ hε (NondegenerateAdjointRepresentation w s) SeparatingRingProjections (Sum.elim C1 card_common_zeros_le_of_not_dvd) _ (fun ζ => funext fun p => hB p ζ) auxiliary_polynomial_substitution_1
    (fun ζ a ζ' b e => ?_) _ B (fun ζ h => ⟨(con ζ).2 h.1, h.2.2⟩) (fun x => ∏ p, x (reindex_sigma_of_admissible K p))
    (fun q => Finset.analyticAt_fun_prod _ fun p _ =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (reindex_sigma_of_admissible K p)).analyticAt q)
    (fun ζ => Finset.prod_ne_zero_iff.2 fun _ _ => Complex.exp_ne_zero _) fun j => ?_
  · obtain ⟨a1, a2⟩ := (con ζ).1 a
    obtain ⟨evr_100, blm_100⟩ := (con ζ').1 b
    have e1 : ∀ a b, local_component_lifting w (exists_local_analytic_test ζ) (Fin.castAdd r a) b = local_component_lifting w (exists_local_analytic_test ζ') (Fin.castAdd r a) b := fun a b => by
      simpa [NondegenerateAdjointRepresentation, leading_block_row_zero] using congrFun (congrFun e (Fin.castAdd r a)) b
    have e2 : local_component_lifting w (exists_local_analytic_test ζ) = local_component_lifting w (exists_local_analytic_test ζ') := by
      ext a b
      induction a using Fin.addCases with
      | left a => exact e1 a b
      | right i =>
        induction b using Fin.addCases with
        | left b => simpa [NondegenerateAdjointRepresentation, leading_block_column_zero] using congrFun (congrFun e (Fin.natAdd g i)) (Fin.castAdd r b)
        | right j => simp only [a1, evr_100, scaled_from_cols_weight_le, e1]
    funext j
    induction j using Fin.addCases with
    | left j => exact congrFun (hi e2) j
    | right j =>
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective j
      have spe_100 := congrFun (congrFun e (Fin.natAdd g i)) (Fin.natAdd g j)
      simp only [NondegenerateAdjointRepresentation, e2, a2.eq, blm_100.eq, Matrix.add_apply, embedded_lower_block_apply] at spe_100
      simp only [characteristic_locus, Matrix.of_apply] at spe_100
      show ζ (reindex_sigma_of_admissible K (i, j)) = ζ' (reindex_sigma_of_admissible K (i, j))
      linear_combination (exists_combined_theta_data (s (i, j)) : ℂ) / 2 * spe_100 - (ζ (reindex_sigma_of_admissible K (i, j)) - ζ' (reindex_sigma_of_admissible K (i, j))) * theta_matrix_mul_self (s (i, j))
  · obtain ⟨transfer_of_algebraic_independent_images, m, co, m1, c1, hT⟩ := hθ j
    obtain ⟨F, f1, f2⟩ := exists_bounded_fourier_series ha M hM w hw transfer_of_algebraic_independent_images m co c1 c hc
    have : ∀ p : Fin r × Fin r, ∃ n : ℕ, (n : ℂ) = 1 + m p.1 * m p.2 * exists_combined_theta_data (s p) := fun p => by
      rcases m1 p.1 with a | a <;> rcases m1 p.2 with b | b <;> rw [a, b]
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
      · cases s p
        · exact ⟨0, by simp [exists_combined_theta_data]⟩
        · exact ⟨2, by simp [exists_combined_theta_data]; norm_num⟩
    choose n hn using this
    have pf : ∀ q, AnalyticAt ℂ (exists_local_analytic_test : (Fin (K + r * r) → ℂ) → _) q := fun q => AnalyticAt.pi fun j =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.castAdd _ j)).analyticAt q
    refine ⟨fun x => F (exists_local_analytic_test x) * ∏ p, x (reindex_sigma_of_admissible K p) ^ n p, fun ζ => ?_, fun q hq => AnalyticAt.fun_mul
      ((f2 _ (map_mem_closure (continuous_iff_continuousAt.2 fun q => (pf q).continuousAt) hq ?_)).comp (pf q))
      (Finset.analyticAt_fun_prod _ fun p _ =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (reindex_sigma_of_admissible K p)).analyticAt q).fun_pow _)⟩
    · show F (matrix_intertwines_complexification (exists_local_analytic_test ζ)) * _ = _
      rw [f1, show θ (NondegenerateAdjointRepresentation w s ζ) j = _ from hT _, ← tsum_mul_right, ← tsum_mul_right]
      refine tsum_congr fun a => ?_
      simp only [matrix_intertwines_complexification, ← Complex.exp_nat_mul, ← Complex.exp_sum, mul_assoc (co a), ← Complex.exp_add, hn, NondegenerateAdjointRepresentation,
        add_mulVec, dotProduct_add, block_quadratic_form_eq_sum]
      congr 2
      have e : ∑ i, ∑ j, eva_110 M transfer_of_algebraic_independent_images m a (Fin.natAdd g i) * (characteristic_locus s ζ + (characteristic_locus s ζ)ᵀ) i j * eva_110 M transfer_of_algebraic_independent_images m a (Fin.natAdd g j) =
          2 * ∑ p : Fin r × Fin r, m p.1 * m p.2 * exists_combined_theta_data (s p) * ζ (reindex_sigma_of_admissible K p) := by
        simp only [eva_110, Fin.addCases_right, Matrix.add_apply, transpose_apply, mul_add, add_mul,
          Finset.sum_add_distrib, characteristic_locus, Matrix.of_apply, Fintype.sum_prod_type, two_mul]
        congr 1
        · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [e, add_div, mul_add, add_assoc, mul_div_cancel_left₀ _ two_ne_zero, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    · rintro _ ⟨ζ, h, rfl⟩
      exact ⟨exists_local_analytic_test ζ, h.2.1, rfl⟩

theorem theta_family_analytic_estimate (h0 : analytic_polynomial_comparison_1) (hch : valuation_subring_cover_condition) (ha : analytic_at_of_summable_monomial_majorant) (M : ℕ) (hM : 0 < M) (δ : ℕ) (ι L κ β : Type)
    [Fintype ι] [Fintype L] [Fintype κ] [Fintype β] {α : Type} [Fintype α] (θ : IteratedIdealBounds (g + r) → α → ℂ)
    (hθ : ∀ k, analytic_level_condition M fun T => θ T k) {ε : ℝ} (hε : 0 < ε) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    prime_transform_condition δ ι L κ β θ ε {T | ReducedPeriodMatrixBounds c B T} := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * (g * r) / c + 1 : ℝ)
  have c1 : 0 < min (c / 2) 1 := by positivity
  have c2 : 0 < min c 1 := by positivity
  obtain ⟨n, K, w, B₁, h1, h2, h3⟩ := hch (g + r) (2 * M) _ ((g + 1) / c + k) (by omega) c1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = B + k * (g * B) + 1 := ⟨_, rfl⟩
  have p1 : 0 ≤ k * (g * B) := by positivity
  have padic_field_derivation : 0 < D := by linarith
  refine projective_image_closed_family _ (fun x : Fin n × (Fin r × Fin r → Bool) => lattice_vector_bound_of_injective h0 ha M hM δ ι L κ β θ hθ hε (w x.1)
    (h1 x.1) (h2 x.1) x.2 k (mul_pos c1 c2) (max (D * B₁) D)) _ fun T hT => ?_
  have hT : ReducedPeriodMatrixBounds c B T := hT
  let Ω : IteratedIdealBounds r := Matrix.of fun i j =>
    (T (Fin.natAdd g i) (Fin.natAdd g j) - if i = j then scaled_from_cols_weight_le k T else 0) / 2
  have h_loc_5453 : Ω.IsSymm := Matrix.IsSymm.ext fun i j => by simp [Ω, hT.auxiliary_polynomial_substitution_1.apply, eq_comm]
  let T' := T - common_zero_iff_of_span_eq g (Ω + Ωᵀ)
  have t1 : ∀ a b, T' (Fin.castAdd r a) b = T (Fin.castAdd r a) b := fun a b => by simp [T', leading_block_row_zero]
  have t2 : ∀ a b, T' a (Fin.castAdd r b) = T a (Fin.castAdd r b) := fun a b => by simp [T', leading_block_column_zero]
  have matrix_submodule_bound_combined : scaled_from_cols_weight_le k T' = scaled_from_cols_weight_le k T := by simp only [scaled_from_cols_weight_le, t1]
  have integral_base_of_positive_level : ∀ i j, T' (Fin.natAdd g i) (Fin.natAdd g j) = if i = j then scaled_from_cols_weight_le k T' else 0 := fun i j => by
    rw [matrix_submodule_bound_combined]
    simp only [T', h_loc_5453.eq, Matrix.sub_apply, embedded_lower_block_apply, Matrix.add_apply]
    simp [Ω]
  have valuation_of_lie_reduction_1 : analytic_jet_coordinates T' = analytic_jet_coordinates T := by simp only [analytic_jet_coordinates, t1]
  have polynomial_criterion_of_valuation_reduction : ∀ i j : Fin r, |(if i = j then scaled_from_cols_weight_le k T else 0).re| ≤ k * (g * B) := fun i j => by
    split_ifs
    · have : (scaled_from_cols_weight_le k T).re = k * ∑ a, (T (Fin.castAdd r a) (Fin.castAdd r a)).re := by simp [scaled_from_cols_weight_le]
      rw [this, abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg k)
      simpa using Finset.sum_le_sum (s := Finset.univ) fun (a : Fin g) _ => hT.re (Fin.castAdd r a) (Fin.castAdd r a)
    · simpa using p1
  have scaled_observable_preserves_invariant_tensors : ReducedPeriodMatrixBounds c D T' := by
    refine ⟨Matrix.IsSymm.ext fun a b => ?_, fun a b => ?_, valuation_of_lie_reduction_1 ▸ hT.lo, valuation_of_lie_reduction_1 ▸ hT.off, valuation_of_lie_reduction_1 ▸ hT.q, by
      simpa only [valuation_of_lie_reduction_1, t1] using hT.v⟩
    · induction a using Fin.addCases with
      | left a => rw [t1, t2, hT.auxiliary_polynomial_substitution_1.apply]
      | right i =>
        induction b using Fin.addCases with
        | left b => rw [t1, t2, hT.auxiliary_polynomial_substitution_1.apply]
        | right j => simp only [integral_base_of_positive_level, eq_comm]
    · induction a using Fin.addCases with
      | left a => rw [t1]; linarith [hT.re (Fin.castAdd r a) b]
      | right i =>
        induction b using Fin.addCases with
        | left b => rw [t2]; linarith [hT.re (Fin.natAdd g i) (Fin.castAdd r b)]
        | right j => rw [integral_base_of_positive_level, matrix_submodule_bound_combined]; linarith [polynomial_criterion_of_valuation_reduction i j]
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := exists_reduced_period_vector hc k hk T' scaled_observable_preserves_invariant_tensors integral_base_of_positive_level
  have i0 := inv_pos.2 padic_field_derivation
  obtain ⟨i, ζ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := h3 (((D⁻¹ : ℝ) : ℂ) • T') (fun a => D⁻¹ * y a) (scaled_observable_preserves_invariant_tensors.auxiliary_polynomial_substitution_1.smul _)
    (fun a => mul_pos i0 (c2.trans_le (mixed_anticommutator_eq_scaled_delta a)))
    (fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos i0, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (y2 a b) i0.le)
    (fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos i0, inv_mul_le_iff₀ padic_field_derivation, mul_one]
      exact scaled_observable_preserves_invariant_tensors.re a b)
    (fun m => by
      have := mul_le_mul_of_nonneg_left (h_le_4472 m) i0.le
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, Finset.mul_sum] at this ⊢
      convert this using 2 with a _ a _
      · ring
      · exact Finset.sum_congr rfl fun b _ => by ring)
  let s : Fin r × Fin r → Bool := fun p => decide (0 ≤ (Ω p.1 p.2).im)
  let ξ : Fin (K i + r * r) → ℂ := Fin.addCases (fun j => D * ζ j) fun j =>
    exists_combined_theta_data (s (finProdFinEquiv.symm j)) * Ω (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  have x1 : local_component_lifting (w i) (exists_local_analytic_test ξ) = T' := by
    ext a b
    have := congrFun (congrFun map_zeta_ratio_inv_action a) b
    have D1 : (D : ℂ) ≠ 0 := by exact_mod_cast padic_field_derivation.ne'
    simp only [local_component_lifting, exists_local_analytic_test, ξ, Fin.addCases_left, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, Complex.ofReal_inv] at this ⊢
    rw [this, mul_inv_cancel_left₀ D1]
  have deformed_anticommutator : characteristic_locus s ξ = Ω := by
    ext a b
    simp only [characteristic_locus, ξ, reindex_sigma_of_admissible, Fin.addCases_right, Matrix.of_apply, Equiv.symm_apply_apply, ← mul_assoc, theta_matrix_mul_self, one_mul]
  refine ⟨(i, s), ξ, ⟨⟨x1 ▸ integral_base_of_positive_level, deformed_anticommutator ▸ h_loc_5453⟩, fun m => ?_, fun j => ?_⟩, by simp only [NondegenerateAdjointRepresentation, x1, deformed_anticommutator, T', sub_add_cancel]⟩
  · rw [x1, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ c1.le) ((h_le_4472 m).trans_eq ?_)
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (mixed_anticommutator_eq_scaled_delta a) (sq_nonneg _)
    · simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc]
  · induction j using Fin.addCases with
    | left j =>
      simp only [ξ, Fin.addCases_left, Complex.im_ofReal_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos padic_field_derivation]
      exact ⟨mul_nonneg padic_field_derivation.le (determinant_product_equations_of_fintype j).1, le_max_of_le_left (mul_le_mul_of_nonneg_left (determinant_product_equations_of_fintype j).2 padic_field_derivation.le)⟩
    | right j =>
      simp only [ξ, Fin.addCases_right]
      generalize finProdFinEquiv.symm j = p
      have b : |(Ω p.1 p.2).re| ≤ max (D * B₁) D := by
        refine le_max_of_le_right ?_
        have evr_100 := abs_le.1 (hT.re (Fin.natAdd g p.1) (Fin.natAdd g p.2))
        have blm_100 := abs_le.1 (polynomial_criterion_of_valuation_reduction p.1 p.2)
        simp only [Ω, Matrix.of_apply, Complex.div_ofNat_re, Complex.sub_re]
        rw [abs_le]
        constructor <;> linarith [evr_100.1, evr_100.2, blm_100.1, blm_100.2]
      by_cases h : 0 ≤ (Ω p.1 p.2).im
      · have : exists_combined_theta_data (s p) = 1 := by simp [s, exists_combined_theta_data, h]
        rw [this, Int.cast_one, one_mul]
        exact ⟨h, b⟩
      · have : exists_combined_theta_data (s p) = -1 := by simp [s, exists_combined_theta_data, h]
        rw [this, Int.cast_neg, Int.cast_one, neg_one_mul, Complex.neg_im, Complex.neg_re, abs_neg]
        exact ⟨by linarith, b⟩

end is_admissible_matrix.analytic_matrix_data
