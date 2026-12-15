module
public import P.NormResidueCharacterEqOne_M81078
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

def derivation_index_compatibility {M : ℕ} (σ : Der_100 g 2 → Der_100 g M) : Prop :=
  ∀ s j, ((σ s).1 j : ℕ) % 2 = s.1 j ∧ ((σ s).2 j : ℕ) % 2 = s.2 j

def rank_reindex_matrix (M : ℕ) (σ : Der_100 g 2 → Der_100 g M) : rational_polynomial_subalgebra g M :=
  ∏ s, ⟨theta_constant M (σ s), derivation_matrix_mem M (σ s)⟩

private theorem compatible_iff_right_inverse {M : ℕ} (σ : Der_100 g 2 → Der_100 g M) :
    derivation_index_compatibility σ ↔ ∀ s, restrict_derivation_rank (σ s) = s := by
  simp [derivation_index_compatibility, restrict_derivation_rank, Prod.ext_iff, funext_iff, Fin.ext_iff, forall_and]

theorem SmoothDomainSurjection.derivative_permutation_iff {M : ℕ} (h2 : 2 ∣ M) (Γ : SmoothDomainSurjection g M) :
    ∃ e : Equiv.Perm (Der_100 g 2), ∀ σ : Der_100 g 2 → Der_100 g M,
      (derivation_index_compatibility σ ↔ derivation_index_compatibility (Γ.perm ∘ σ ∘ e)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, fun σ => ⟨fun _ s j => ((σ s).1 j).elim0, fun _ s j => ((σ s).1 j).elim0⟩⟩
  have h_ne_209 : 2 ≤ M := Nat.le_of_dvd hM h2
  set p : Der_100 g 2 → Der_100 g 2 := fun t => restrict_derivation_rank (Γ.perm (extend_derivation_rank h_ne_209 t)) with hp
  have hcomm : ∀ a, restrict_derivation_rank (Γ.perm a) = p (restrict_derivation_rank a) := fun a => by
    have h : rank_data_compatible a (extend_derivation_rank h_ne_209 (restrict_derivation_rank a)) :=
      (rank_relation_iff_reduction_eq _ _).2 (reduction_lift_1 h_ne_209 _).symm
    exact (rank_relation_iff_reduction_eq _ _).1 (Γ.coordinate_compatibility _ _ h)
  have hsurj : Function.Surjective p := fun t => ⟨restrict_derivation_rank (Γ.perm.symm (extend_derivation_rank h_ne_209 t)), by
    rw [← hcomm, Equiv.apply_symm_apply, reduction_lift_1]⟩
  have hinj : Function.Injective p := Finite.injective_iff_surjective.2 hsurj
  refine ⟨(Equiv.ofBijective p ⟨hinj, hsurj⟩).symm, fun σ => ?_⟩
  have hpe : ∀ s, p ((Equiv.ofBijective p ⟨hinj, hsurj⟩).symm s) = s :=
    (Equiv.ofBijective p ⟨hinj, hsurj⟩).apply_symm_apply
  simp only [compatible_iff_right_inverse, Function.comp_apply, hcomm]
  constructor
  · intro h s
    rw [h, hpe]
  · intro h s
    obtain ⟨t, rfl⟩ := (Equiv.ofBijective p ⟨hinj, hsurj⟩).symm.surjective s
    exact hinj ((h t).trans (hpe t).symm)
theorem theta_level_norm_exponential_bound (g : ℕ) {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {c : ℝ}
    (hc : 0 < c) : ∃ C c' : ℝ, 0 < c' ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ →
      ∀ σ : Der_100 g 2 → Der_100 g M, derivation_index_compatibility σ →
        ‖theta_level_value M τ σ‖ ≤ C * Real.exp (-c' * period_matrix_bound τ) := by
  obtain ⟨C₀, hC₀⟩ := exists_uniform_theta_bound_1 g hc
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set K := max C₀ 1
  set B : Der_100 g M → ℝ := fun x => ∑' n : Fin g → ℤ,
    Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ j, ((n j : ℝ) + ((x.1 j : ℕ) : ℝ) / M) ^ 2) with hB
  have hB0 : ∀ x, 0 ≤ B x := fun x => tsum_nonneg fun n => (Real.exp_pos _).le
  refine ⟨(∑ x, B x) * K ^ Fintype.card (Der_100 g 2), Real.pi * c * (1 / M) ^ 2 / 2, by positivity,
    fun τ hτ σ hσ => ?_⟩
  set s₀ : Der_100 g 2 := (fun _ => 1, fun _ => 0)
  have h₀ : ‖theta_value_at_level M τ (σ s₀)‖ ≤ Real.exp (-(Real.pi * c * (1 / M) ^ 2 / 2) * period_matrix_bound τ) * ∑ x, B x := by
    have hθ : theta_value_at_level M τ (σ s₀) = theta_multiderivative_term 0 τ (fun j => (((σ s₀).1 j : ℕ) : ℝ) / M)
        fun j => ((((((σ s₀).2 j : ℕ) : ℝ) / M : ℝ)) : ℂ) := by
      rw [theta_value_at_level, theta_value_eq_zero_shift, theta_partial_derivative]
      congr 1
      funext j
      simp
    rw [hθ]
    refine (theta_term_norm_le_gaussian hc (by positivity) hτ _ _ fun j n =>
      inv_level_le_abs_odd_shift hM h2 (hσ s₀ j).1 n).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun x _ => hB0 x) (Finset.mem_univ (σ s₀)))
      (Real.exp_pos _).le
  have h₁ : ∀ s, ‖theta_value_at_level M τ (σ s)‖ ≤ K := fun s =>
    ((norm_le_pi_norm (theta_value_at_level M τ) (σ s)).trans (hC₀ _ τ hτ)).trans (le_max_left _ _)
  have h_mem_588 : ∏ s ∈ Finset.univ.erase s₀, ‖theta_value_at_level M τ (σ s)‖ ≤
      K ^ Fintype.card (Der_100 g 2) :=
    calc _ ≤ ∏ _s ∈ Finset.univ.erase s₀, K :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => h₁ s
      _ = K ^ (Finset.univ.erase s₀).card := Finset.prod_const K
      _ ≤ K ^ Fintype.card (Der_100 g 2) :=
          pow_le_pow_right₀ (le_max_right _ _) (Finset.card_erase_le.trans_eq Finset.card_univ)
  rw [theta_level_value, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  calc _ ≤ Real.exp (-(Real.pi * c * (1 / M) ^ 2 / 2) * period_matrix_bound τ) * (∑ x, B x) *
        K ^ Fintype.card (Der_100 g 2) :=
        mul_le_mul h₀ h_mem_588 (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans h₀)
    _ = _ := by ring

def rank_parameter_condition (g M : ℕ) : Prop :=
  (∀ σ : Der_100 g 2 → Der_100 g M, derivation_index_compatibility σ →
    rank_reindex_matrix M σ ∈ (Ideal.span (Set.range fun f : Frame g M =>
      (⟨frame_index M f, frame_index_mem_subalgebra M f⟩ : rational_polynomial_subalgebra g M))).radical ∧
    rank_reindex_matrix M σ ∈ (Ideal.span (Set.range fun E : Fin g → Der_100 g M =>
      (⟨rank_index_polynomial M E, rank_index_mem_subalgebra M E⟩ : rational_polynomial_subalgebra g M))).radical) ∧
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∃ σ : Der_100 g 2 → Der_100 g M, derivation_index_compatibility σ ∧ theta_level_value M τ σ ≠ 0

private theorem scaled_theta_level_coordinate_formula (M : ℕ) (σ : Der_100 g 2 → Der_100 g M)
    (x : complex_coordinate_domain g) :
    (rank_reindex_matrix M σ).1.1 x = x.1 none ^ 4 ^ g * theta_level_value M (matrix_of_coordinates x.1) σ := by
  have h : (rank_reindex_matrix M σ).1 = ∏ s, theta_constant M (σ s) := by
    simp [rank_reindex_matrix]
  change holomorphic_subalgebra.value_1 x (rank_reindex_matrix M σ).1 = _
  rw [h, map_prod]
  change ∏ s, (theta_constant M (σ s)).1 x = _
  simp only [theta_coordinate_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    card_binary_rank_conditions, theta_level_value]

private theorem exists_scaled_theta_level_family {M : ℕ} (hB : homogeneous_dependence_of_norm_bound g M) {ι : Type}
    [Fintype ι] {N : ℕ} (hN : 0 < N) (G : ι → polynomial_index_space_1 g) (hG : ∀ i, G i ∈ rational_polynomial_subalgebra g M)
    (f : Matrix (Fin g) (Fin g) ℂ → ι → ℂ)
    (hGf : ∀ i (x : complex_coordinate_domain g), (G i).1 x = x.1 none ^ (N * 4 ^ g) * f (matrix_of_coordinates x.1) i)
    (σ : Der_100 g 2 → Der_100 g M) {C : ℝ}
    (hC : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ‖theta_level_value M τ σ‖ ^ N ≤ C * ‖f τ‖) :
    rank_reindex_matrix M σ ∈ (Ideal.span (Set.range fun i => (⟨G i, hG i⟩ : rational_polynomial_subalgebra g M))).radical := by
  have hχ : ∀ x : complex_coordinate_domain g, ((rank_reindex_matrix M σ).1 ^ N).1 x =
      x.1 none ^ (N * 4 ^ g * 1) * theta_level_value M (matrix_of_coordinates x.1) σ ^ N := fun x => by
    change holomorphic_subalgebra.value_1 x ((rank_reindex_matrix M σ).1 ^ N) = _
    rw [map_pow]
    change ((rank_reindex_matrix M σ).1.1 x) ^ N = _
    rw [scaled_theta_level_coordinate_formula, mul_pow, ← pow_mul, mul_one, mul_comm (4 ^ g) N]
  have hbound : ∀ x : complex_coordinate_domain g, ‖((rank_reindex_matrix M σ).1 ^ N).1 x‖ ≤
      C * ‖fun i => (G i).1 x‖ ^ 1 := fun x => by
    have wed_100 : (fun i => (G i).1 x) = x.1 none ^ (N * 4 ^ g) • f (matrix_of_coordinates x.1) :=
      funext fun i => by rw [hGf, Pi.smul_apply, smul_eq_mul]
    rw [hχ, wed_100, pow_one]
    simp only [norm_smul, norm_mul, norm_pow, mul_one]
    calc ‖x.1 none‖ ^ (N * 4 ^ g) * ‖theta_level_value M (matrix_of_coordinates x.1) σ‖ ^ N
        ≤ ‖x.1 none‖ ^ (N * 4 ^ g) * (C * ‖f (matrix_of_coordinates x.1)‖) :=
          mul_le_mul_of_nonneg_left (hC _ x.2) (by positivity)
      _ = C * (‖x.1 none‖ ^ (N * 4 ^ g) * ‖f (matrix_of_coordinates x.1)‖) := by ring
  obtain ⟨m, Q, hQ, heq⟩ := hB ι (N * 4 ^ g) 1 G ((rank_reindex_matrix M σ).1 ^ N)
    (fun i => ⟨hG i, fun τ => f τ i, hGf i⟩) (by positivity)
    ((rational_polynomial_subalgebra g M).pow_mem (rank_reindex_matrix M σ).2 N)
    ⟨fun τ => theta_level_value M τ σ ^ N, hχ⟩ ⟨C, hbound⟩
  set G' : ι → rational_polynomial_subalgebra g M := fun i => ⟨G i, hG i⟩ with hG'
  have com_102 : ∀ R : MvPolynomial ι ℚ, (rational_polynomial_subalgebra g M).val (MvPolynomial.aeval G' R) =
      MvPolynomial.aeval G R := fun R =>
    AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℚ) (f := G') (rational_polynomial_subalgebra g M).val) R
  have heq' : (rank_reindex_matrix M σ ^ N) ^ m + ∑ j ∈ Finset.range m,
      MvPolynomial.aeval G' (Q (m - j)) * (rank_reindex_matrix M σ ^ N) ^ j = 0 := by
    have hc : ∀ R : MvPolynomial ι ℚ, ((MvPolynomial.aeval G' R : rational_polynomial_subalgebra g M) : polynomial_index_space_1 g) =
        MvPolynomial.aeval G R := com_102
    have key : (((rank_reindex_matrix M σ ^ N) ^ m + ∑ j ∈ Finset.range m,
        MvPolynomial.aeval G' (Q (m - j)) * (rank_reindex_matrix M σ ^ N) ^ j : rational_polynomial_subalgebra g M) : polynomial_index_space_1 g) =
          ((0 : rational_polynomial_subalgebra g M) : polynomial_index_space_1 g) := by
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_zero,
        AddSubmonoidClass.coe_finsetSum, hc]
      exact heq
    exact Subtype.val_injective key
  have hmem : ∀ j ∈ Finset.range m, MvPolynomial.aeval G' (Q (m - j)) * (rank_reindex_matrix M σ ^ N) ^ j ∈
      Ideal.span (Set.range G') := fun j hj =>
    Ideal.mul_mem_right _ _ (homogeneous_aeval_mem_span G' (hQ (m - j))
      (by have := Finset.mem_range.1 hj; rw [mul_one]; omega))
  refine ⟨N * m, ?_⟩
  rw [pow_mul, eq_neg_of_add_eq_zero_left heq']
  exact neg_mem (Ideal.sum_mem _ hmem)

private theorem rational_polynomial_matrix_relation {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (hB : homogeneous_dependence_of_norm_bound g M)
    {c : ℝ} (hc : 0 < c) (h_loc_10644 : complex_matrix_bound_2 g M c) {ι : Type} [Fintype ι] [Nonempty ι] {k : ℕ} (hk : 0 < k)
    (F : ι → polynomial_index_space_1 g) (hF : ∀ i, F i ∈ rational_polynomial_subalgebra g M) (f : Matrix (Fin g) (Fin g) ℂ → ι → ℂ)
    (hFf : ∀ i (x : complex_coordinate_domain g), (F i).1 x = x.1 none ^ k * f (matrix_of_coordinates x.1) i)
    (hf : ∀ (Γ : SmoothDomainSurjection g M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ → ∀ i', ∃ i,
      ‖f τ i‖ = ‖Γ.factor τ‖ ^ k * ‖f (Γ.act τ) i'‖)
    {C₃ K : ℝ} (h_loc_13037 : 0 < C₃)
    (hei_109 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ → C₃ * Real.exp (-K * period_matrix_bound τ / M ^ 2) ≤ ‖f τ‖)
    (hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ → 1 / 2 ≤ ‖theta_value_at_level M τ‖)
    {σ : Der_100 g 2 → Der_100 g M} (hσ : derivation_index_compatibility σ) :
    rank_reindex_matrix M σ ∈ (Ideal.span (Set.range fun i => (⟨F i, hF i⟩ : rational_polynomial_subalgebra g M))).radical := by
  have : Nonempty (Der_100 g M) := ⟨(fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)⟩
  obtain ⟨C₁, c', hc', hχ₁⟩ := theta_level_norm_exponential_bound g hM h2 hc
  obtain ⟨D, hD0, hχ⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ → ∀ σ : Der_100 g 2 → Der_100 g M,
      derivation_index_compatibility σ → ‖theta_level_value M τ σ‖ ≤ D * Real.exp (-c' * period_matrix_bound τ) :=
    ⟨max C₁ 0, le_max_right _ _, fun τ hτ σ hσ =>
      (hχ₁ τ hτ σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  obtain ⟨N, h_loc_21313, h_le_2560⟩ : ∃ N : ℕ, k ≤ N * 4 ^ g ∧ K / M ^ 2 ≤ N * c' := by
    refine ⟨k + ⌈K / M ^ 2 / c'⌉₊, (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity)), ?_⟩
    have h1 := Nat.le_ceil (K / M ^ 2 / c')
    rw [div_le_iff₀ hc'] at h1
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hc'.le]
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at h_loc_21313
      omega
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, k + r = N * 4 ^ g := ⟨N * 4 ^ g - k, by omega⟩
  let G : ι × Der_100 g M → polynomial_index_space_1 g := fun p => F p.1 * theta_constant M p.2 ^ r
  have hG : ∀ p, G p ∈ rational_polynomial_subalgebra g M := fun p =>
    (rational_polynomial_subalgebra g M).mul_mem (hF p.1) ((rational_polynomial_subalgebra g M).pow_mem (derivation_matrix_mem M p.2) r)
  let invariant_eq_prod_one_sub_sq : Matrix (Fin g) (Fin g) ℂ → ι × Der_100 g M → ℂ := fun τ p =>
    f τ p.1 * theta_value_at_level M τ p.2 ^ r
  have hGf : ∀ p (x : complex_coordinate_domain g), (G p).1 x = x.1 none ^ (N * 4 ^ g) * invariant_eq_prod_one_sub_sq (matrix_of_coordinates x.1) p := by
    intro p x
    change holomorphic_subalgebra.value_1 x (F p.1 * theta_constant M p.2 ^ r) = _
    rw [map_mul, map_pow]
    change (F p.1).1 x * ((theta_constant M p.2).1 x) ^ r = _
    rw [hFf, theta_coordinate_apply, ← hr]
    ring
  have hbound : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ‖theta_level_value M τ σ‖ ^ N ≤ D ^ N / C₃ * 2 ^ r * ‖invariant_eq_prod_one_sub_sq τ‖ := by
    intro τ hτ
    obtain ⟨Γ, hΓ⟩ := h_loc_10644 τ hτ
    obtain ⟨e, he⟩ := Γ.derivative_permutation_iff h2
    have hμ : 0 < ‖Γ.factor τ‖ := norm_pos_iff.2 (Γ.scalar_ne_zero_of_coord_ne_zero τ hτ)
    have h_loc_23201 : ∀ a, ‖theta_value_at_level M τ a‖ = ‖Γ.factor τ‖ * ‖theta_value_at_level M (Γ.act τ) (Γ.perm a)‖ := fun a => by
      rw [Γ.theta_value_eq_phase_mul τ hτ a, norm_mul, norm_mul, norm_pow, norm_residue_character_eq_one, one_pow, one_mul]
    have h_loc_19576 := norm_theta_level_value Γ.perm e.symm h_loc_23201 σ
    rw [Equiv.symm_symm] at h_loc_19576
    have hσ' : derivation_index_compatibility fun s => Γ.perm (σ (e s)) := (he σ).1 hσ
    have ht : 0 ≤ period_matrix_bound (Γ.act τ) := Finset.sum_nonneg fun j _ => hc.le.trans (hΓ.2.2.1 j)
    have h1 : ‖theta_level_value M (Γ.act τ) fun s => Γ.perm (σ (e s))‖ ^ N ≤
        D ^ N * Real.exp (-K * period_matrix_bound (Γ.act τ) / M ^ 2) := by
      calc _ ≤ (D * Real.exp (-c' * period_matrix_bound (Γ.act τ))) ^ N :=
            pow_le_pow_left₀ (norm_nonneg _) (hχ _ hΓ _ hσ') N
        _ = D ^ N * Real.exp (-c' * period_matrix_bound (Γ.act τ)) ^ N := mul_pow _ _ _
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hD0 _)
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          have : -K * period_matrix_bound (Γ.act τ) / M ^ 2 = -(K / M ^ 2) * period_matrix_bound (Γ.act τ) := by ring
          rw [this]
          linarith [mul_le_mul_of_nonneg_right h_le_2560 ht]
    have h2' : C₃ * Real.exp (-K * period_matrix_bound (Γ.act τ) / M ^ 2) ≤ ‖f (Γ.act τ)‖ := hei_109 _ hΓ
    have h3 : 1 ≤ (2 * ‖theta_value_at_level M (Γ.act τ)‖) ^ r := one_le_pow₀ (by linarith [hθ _ hΓ])
    obtain ⟨i', hi'⟩ := exists_norm_le_coordinate (f (Γ.act τ))
    obtain ⟨a', ha'⟩ := exists_norm_le_coordinate (theta_value_at_level M (Γ.act τ))
    obtain ⟨i, hi⟩ := hf Γ τ hτ i'
    have hg : ‖invariant_eq_prod_one_sub_sq τ (i, Γ.perm.symm a')‖ ≤ ‖invariant_eq_prod_one_sub_sq τ‖ := norm_le_pi_norm _ _
    have h_loc_14390 : ‖invariant_eq_prod_one_sub_sq τ (i, Γ.perm.symm a')‖ = ‖Γ.factor τ‖ ^ (N * 4 ^ g) *
        (‖f (Γ.act τ) i'‖ * ‖theta_value_at_level M (Γ.act τ) a'‖ ^ r) := by
      change ‖f τ i * theta_value_at_level M τ (Γ.perm.symm a') ^ r‖ = _
      rw [norm_mul, norm_pow, hi, h_loc_23201, Equiv.apply_symm_apply, ← hr]
      ring
    have hE : Real.exp (-K * period_matrix_bound (Γ.act τ) / M ^ 2) ≤ ‖f (Γ.act τ)‖ / C₃ := by
      rw [le_div_iff₀ h_loc_13037]
      linarith
    rw [h_loc_19576, mul_pow, ← pow_mul]
    calc ‖Γ.factor τ‖ ^ (4 ^ g * N) * ‖theta_level_value M (Γ.act τ) fun s => Γ.perm (σ (e s))‖ ^ N
        ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * Real.exp (-K * period_matrix_bound (Γ.act τ) / M ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ)‖ / C₃)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (pow_nonneg hD0 _)) (by positivity)
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ)‖ / C₃)) *
            (2 * ‖theta_value_at_level M (Γ.act τ)‖) ^ r :=
          le_mul_of_one_le_right (mul_nonneg (by positivity)
            (mul_nonneg (pow_nonneg hD0 _) (div_nonneg (norm_nonneg _) h_loc_13037.le))) h3
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ) i'‖ / C₃)) *
            (2 * ‖theta_value_at_level M (Γ.act τ) a'‖) ^ r := by
          gcongr
      _ = D ^ N / C₃ * 2 ^ r * (‖Γ.factor τ‖ ^ (N * 4 ^ g) *
            (‖f (Γ.act τ) i'‖ * ‖theta_value_at_level M (Γ.act τ) a'‖ ^ r)) := by
          rw [mul_comm (4 ^ g) N]
          ring
      _ ≤ D ^ N / C₃ * 2 ^ r * ‖invariant_eq_prod_one_sub_sq τ‖ := by
          rw [← h_loc_14390]
          exact mul_le_mul_of_nonneg_left hg
            (mul_nonneg (div_nonneg (pow_nonneg hD0 _) h_loc_13037.le) (by positivity))
  refine Ideal.radical_mono ?_ (exists_scaled_theta_level_family hB hN G hG invariant_eq_prod_one_sub_sq hGf σ hbound)
  rw [Ideal.span_le]
  rintro _ ⟨p, rfl⟩
  have hp : (⟨G p, hG p⟩ : rational_polynomial_subalgebra g M) =
      ⟨F p.1, hF p.1⟩ * ⟨theta_constant M p.2, derivation_matrix_mem M p.2⟩ ^ r :=
    Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_pow])
  exact Set.mem_of_eq_of_mem hp (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨p.1, rfl⟩))

theorem ideal_bound_of_finite_bounds {g M : ℕ} {c : ℝ} (hL : finite_size_condition g c M)
    (hF : ∀ g' ≤ g, derivation_rank_condition g' M) : rank_parameter_condition g M := by
  have hc := hL.pos_of_finite_size
  have hM := hL.localized_indicator_weight_sub_eq
  have h4 := hL.four_divides_size
  have hA := hL.matrix_bound_of_finite_size
  have h_loc_18589 : complex_matrix_bound_2 g M c := hL.matrix_size_of_le le_rfl
  obtain ⟨K₁, -, hW⟩ := exp_le_norm_derivation_divergence g hc
  obtain ⟨K₂, -, hD⟩ := theta_matrix_norm_lower_bound g hc
  obtain ⟨K₃, -, hP⟩ := exists_representative_exponential_bound g hc
  have h_loc_15807 : uniform_parameter_bound g c (1 / 2) M :=
    (hA g le_rfl).1.mono (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast two_le_matrix_size_bound g))
  have h2 : 2 ∣ M := (by norm_num : 2 ∣ 4).trans h4
  have h_ne_209 : 2 ≤ M := Nat.le_of_dvd hM h2
  have hB := (hF g le_rfl).2.2.2.1
  have : Nonempty (Der_100 g M) := ⟨(fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)⟩
  have hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ → 1 / 2 ≤ ‖theta_value_at_level M τ‖ := fun τ hτ => by
    obtain ⟨l, level_ne_one, hl⟩ := theta_eq_linear_combination (g := g) hM 0
    have h := h_loc_15807 τ hτ 0 (fun j => by simp) 0 (by simp)
    rw [hl 0 τ hτ.1 0] at h
    have ht : theta_series_lattice_term τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by simp [theta_series_lattice_term]
    have hw : weighted_degree_1 (0 : Multiset (Fin g)) (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
      simp [weighted_degree_1]
    rw [ht, hw, norm_one] at h
    simp only [mul_one] at h
    have h_loc_9611 : ∀ a, theta_partial_derivative 0 M τ 0 a = theta_value_at_level M τ a := fun a => by
      rw [theta_value_at_level, theta_value_eq_zero_shift]
    simp only [h_loc_9611] at h
    have hS : ‖∑ a, l a * theta_value_at_level M τ a‖ ≤ ‖theta_value_at_level M τ‖ :=
      calc ‖∑ a, l a * theta_value_at_level M τ a‖ ≤ ∑ a, ‖l a * theta_value_at_level M τ a‖ := norm_sum_le _ _
        _ ≤ ∑ a, ‖l a‖ * ‖theta_value_at_level M τ‖ := Finset.sum_le_sum fun a _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
        _ = (∑ a, ‖l a‖) * ‖theta_value_at_level M τ‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ‖theta_value_at_level M τ‖ := mul_le_mul_of_nonneg_right level_ne_one (norm_nonneg _)
        _ = ‖theta_value_at_level M τ‖ := one_mul _
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hsq : 1 / 2 / (M : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h1 := norm_sub_norm_le (1 : ℂ) (∑ a, l a * theta_value_at_level M τ a)
    rw [norm_sub_rev, norm_one] at h1
    linarith
  obtain ⟨C₃, h_loc_13037, h_le_7011⟩ := hW M hM hA
  obtain ⟨C₄, h_loc_13704, h_le_1990⟩ := hD M hM hA
  refine ⟨fun σ hσ => ⟨?_, ?_⟩, fun τ hτ => ?_⟩
  · exact rational_polynomial_matrix_relation hM h2 hB hc (h_loc_18589) (k := matrix_size_bound_3 g)
      (by unfold matrix_size_bound_3; positivity) (frame_index M) (frame_index_mem_subalgebra M) (derivation_divergence M)
      (frame_index_apply M) (fun Γ τ hτ f' => ⟨Γ.perm.symm ∘ f', by
        rw [Γ.siegel_divergence_bound hτ, norm_mul, norm_mul, norm_pow, norm_pow, norm_residue_character_eq_one, one_pow, one_mul,
          show Γ.perm ∘ (Γ.perm.symm ∘ f') = f' from funext fun x => Γ.perm.apply_symm_apply (f' x)]⟩)
      h_loc_13037 h_le_7011 hθ hσ
  · exact rational_polynomial_matrix_relation hM h2 hB hc (h_loc_18589) (k := g + 2) (by omega) (rank_index_polynomial M)
      (rank_index_mem_subalgebra M) (theta_matrix_value M) (theta_matrix_polynomial_eval M) (fun Γ τ hτ E => ⟨Γ.perm.symm ∘ E, by
        rw [Γ.matrix_relation_of_row_factorization τ hτ, norm_mul, norm_mul, norm_pow, norm_pow, norm_residue_character_eq_one, one_pow,
          one_mul, show Γ.perm ∘ (Γ.perm.symm ∘ E) = E from funext fun x => Γ.perm.apply_symm_apply (E x)]⟩)
      h_loc_13704 h_le_1990 hθ hσ
  · obtain ⟨Γ, hΓ⟩ := h_loc_18589 τ hτ
    obtain ⟨e, he⟩ := Γ.derivative_permutation_iff h2
    obtain ⟨C₅, h_le_3560, h_loc_11658⟩ := hP M hM hL.half_size_condition h2
    choose σ' h_loc_11049 h_arg_8207 using fun t : Der_100 g 2 => h_loc_11658 (Γ.act τ) hΓ (extend_derivation_rank h_ne_209 t)
    have hσ' : derivation_index_compatibility σ' := (compatible_iff_right_inverse σ').2 fun t =>
      ((rank_relation_iff_reduction_eq _ _).1 (h_loc_11049 t)).trans (reduction_lift_1 h_ne_209 t)
    refine ⟨fun s => Γ.perm.symm (σ' (e.symm s)), (he _).2 ?_, ?_⟩
    · have hcomp : (Γ.perm ∘ (fun s => Γ.perm.symm (σ' (e.symm s))) ∘ e) = σ' := funext fun s => by simp
      rw [hcomp]
      exact hσ'
    · rw [theta_level_value, Finset.prod_ne_zero_iff]
      intro s _
      rw [Γ.theta_value_eq_phase_mul τ hτ, Equiv.apply_symm_apply]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ fun h0 => ?_) (Γ.scalar_ne_zero_of_coord_ne_zero τ hτ)) fun h0 => ?_
      · have h1 := norm_residue_character_eq_one M
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      · have h1 := h_arg_8207 (e.symm s)
        rw [h0, norm_zero] at h1
        exact absurd h1 (not_le.2 (mul_pos h_le_3560 (Real.exp_pos _)))

theorem eventually_ideal_matrix_of_polynomial (hr : complex_matrix_condition) (hf : eventual_level_conditions_at_multiples_of_four) (g : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → rank_parameter_condition g M := by
  obtain ⟨c, M₀, hL⟩ := eventually_finite_size_of_matrix_condition hr g
  choose M₁ hM₁ using hf
  refine ⟨M₀ + ∑ g' ∈ Finset.range (g + 1), M₁ g', fun M hM h_loc_10984 h4 => ?_⟩
  refine ideal_bound_of_finite_bounds (hL M (by omega) hM h4) fun g' hg' => ?_
  have hle : M₁ g' ≤ ∑ g' ∈ Finset.range (g + 1), M₁ g' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hg'))
  exact hM₁ g' M hM (by omega) h4

end w_arith.AbelianHeights_1
