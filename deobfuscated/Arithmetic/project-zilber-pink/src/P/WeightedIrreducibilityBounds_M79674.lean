import P.ExistsBoundedReductionOfLocalBounds_M65681
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.number_field_prime_condition_16
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

def WeightedIrreducibilityBounds {a b : Type} (X : ℕ → Matrix a b ℂ) : Prop :=
  ∀ N : ℕ, 0 < N → ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K, 0 < K → K₀ ∣ K → ∃ Z, X K = (N : ℂ) • prime_ideal_matrix_lift Z
def has_normalized_inverse_data {a b : Type} (X : ℕ → Matrix a b ℂ) : Prop := ∃ D : ℕ, 0 < D ∧ ∀ K, ∃ Z, (D : ℂ) • X K = prime_ideal_matrix_lift Z
section
variable {a b c : Type} {X X' : ℕ → Matrix a b ℂ} {Y : ℕ → Matrix b c ℂ}
theorem prime_matrix_lift_add (A B : Matrix a b ℤ) : prime_ideal_matrix_lift (A + B) = prime_ideal_matrix_lift A + prime_ideal_matrix_lift B := by ext; simp [prime_ideal_matrix_lift]
theorem prime_matrix_lift_sub (A B : Matrix a b ℤ) : prime_ideal_matrix_lift (A - B) = prime_ideal_matrix_lift A - prime_ideal_matrix_lift B := by ext; simp [prime_ideal_matrix_lift]
theorem matrix_lift_neg (A : Matrix a b ℤ) : prime_ideal_matrix_lift (-A) = -prime_ideal_matrix_lift A := by ext; simp [prime_ideal_matrix_lift]
theorem matrix_lift_int_smul (n : ℤ) (A : Matrix a b ℤ) : prime_ideal_matrix_lift (n • A) = (n : ℂ) • prime_ideal_matrix_lift A := by ext; simp [prime_ideal_matrix_lift, -zsmul_eq_mul]
theorem matrix_lift_mul [Fintype b] (A : Matrix a b ℤ) (B : Matrix b c ℤ) : prime_ideal_matrix_lift (A * B) = prime_ideal_matrix_lift A * prime_ideal_matrix_lift B := by ext; simp [prime_ideal_matrix_lift, mul_apply]
theorem matrix_lift_transpose (A : Matrix a b ℤ) : prime_ideal_matrix_lift Aᵀ = (prime_ideal_matrix_lift A)ᵀ := rfl
theorem WeightedIrreducibilityBounds.congr (h : WeightedIrreducibilityBounds X) (e : ∀ K, 0 < K → X' K = X K) : WeightedIrreducibilityBounds X' := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN; ⟨K₀, h0, fun K p q => e K p ▸ h K p q⟩
theorem WeightedIrreducibilityBounds.add (h : WeightedIrreducibilityBounds X) (h' : WeightedIrreducibilityBounds X') : WeightedIrreducibilityBounds fun K => X K + X' K := fun N hN => by
  obtain ⟨K₀, h0, h⟩ := h N hN
  obtain ⟨K₁, h1, h'⟩ := h' N hN
  refine ⟨K₀ * K₁, by positivity, fun K p q => ?_⟩
  obtain ⟨Z, e⟩ := h K p ((Dvd.intro _ rfl).trans q)
  obtain ⟨Z', e'⟩ := h' K p ((Dvd.intro_left _ rfl).trans q)
  exact ⟨Z + Z', by rw [prime_matrix_lift_add, smul_add, ← e, ← e']⟩
theorem WeightedIrreducibilityBounds.exi_106 (h : WeightedIrreducibilityBounds X) : WeightedIrreducibilityBounds fun K => -X K := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨-Z, by rw [matrix_lift_neg, smul_neg, ← e]⟩⟩
theorem WeightedIrreducibilityBounds.fg_adjoin_and_is_transcendence_basis (h : WeightedIrreducibilityBounds X) (h' : WeightedIrreducibilityBounds X') : WeightedIrreducibilityBounds fun K => X K - X' K := (h.add h'.exi_106).congr fun _ _ => sub_eq_add_neg _ _
theorem WeightedIrreducibilityBounds.cont_diff_at_smul_fderiv_apply {a' b' : Type} (h : WeightedIrreducibilityBounds X) (f : a' → b' → a) (f' : a' → b' → b) :
    WeightedIrreducibilityBounds fun K => Matrix.of fun i j => X K (f i j) (f' i j) := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨Matrix.of fun i j => Z (f i j) (f' i j), by simp only [e]; rfl⟩⟩
theorem WeightedIrreducibilityBounds.T (h : WeightedIrreducibilityBounds X) : WeightedIrreducibilityBounds fun K => (X K)ᵀ := h.cont_diff_at_smul_fderiv_apply (fun _ j => j) fun i _ => i
theorem WeightedIrreducibilityBounds.hol_100 (h : WeightedIrreducibilityBounds X) {D : ℕ} (hD : 0 < D) : WeightedIrreducibilityBounds fun K => (D : ℂ)⁻¹ • X K := fun N hN => by
  obtain ⟨K₀, h0, h⟩ := h (D * N) (by positivity)
  refine ⟨K₀, h0, fun K p q => (h K p q).imp fun Z e => ?_⟩
  beta_reduce
  rw [e, Nat.cast_mul, mul_smul, inv_smul_smul₀ (by exact_mod_cast hD.ne')]
theorem WeightedIrreducibilityBounds.mul [Fintype b] (h : WeightedIrreducibilityBounds X) (h' : has_normalized_inverse_data Y) : WeightedIrreducibilityBounds fun K => X K * Y K := fun N hN => by
  obtain ⟨D, hD, h'⟩ := h'
  obtain ⟨K₀, h0, h⟩ := h (N * D) (by positivity)
  refine ⟨K₀, h0, fun K p q => ?_⟩
  obtain ⟨Z, e⟩ := h K p q
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨Z * Z', by simp only [e, matrix_lift_mul, ← e', Matrix.smul_mul, Matrix.mul_smul, Nat.cast_mul, mul_smul]⟩
theorem has_normalized_inverse_data.cont_diff_at_smul_fderiv_apply {a' b' : Type} (h : has_normalized_inverse_data X) (f : a' → b' → a) (f' : a' → b' → b) :
    has_normalized_inverse_data fun K => Matrix.of fun i j => X K (f i j) (f' i j) :=
  let ⟨D, h0, h⟩ := h
  ⟨D, h0, fun K => let ⟨Z, e⟩ := h K; ⟨Matrix.of fun i j => Z (f i j) (f' i j), by
    ext i j; exact congrFun (congrFun e _) _⟩⟩
theorem has_normalized_inverse_data.T (h : has_normalized_inverse_data X) : has_normalized_inverse_data fun K => (X K)ᵀ := h.cont_diff_at_smul_fderiv_apply (fun _ j => j) fun i _ => i
theorem has_normalized_inverse_data.mul_mem_ideal_smul_subalgebra [Fintype b] (h : has_normalized_inverse_data X) (h' : WeightedIrreducibilityBounds Y) : WeightedIrreducibilityBounds fun K => X K * Y K :=
  (h'.T.mul h.T).T.congr fun K _ => by simp
theorem integer_matrix_lift_condition (Z : ℕ → Matrix a b ℤ) : has_normalized_inverse_data fun K => prime_ideal_matrix_lift (Z K) := ⟨1, one_pos, fun K => ⟨Z K, by simp⟩⟩
theorem has_normalized_inverse_data.add (h : has_normalized_inverse_data X) (h' : has_normalized_inverse_data X') : has_normalized_inverse_data fun K => X K + X' K := by
  obtain ⟨D, h0, h⟩ := h
  obtain ⟨D', h1, h'⟩ := h'
  refine ⟨D * D', by positivity, fun K => ?_⟩
  obtain ⟨Z, e⟩ := h K
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨(D' : ℤ) • Z + (D : ℤ) • Z', by rw [prime_matrix_lift_add, matrix_lift_int_smul, matrix_lift_int_smul, ← e, ← e']; push_cast; module⟩
theorem has_normalized_inverse_data.point_condition_zsmul (h : has_normalized_inverse_data X) (k : ℕ → ℤ) : has_normalized_inverse_data fun K => (k K : ℂ) • X K :=
  let ⟨D, h0, h⟩ := h
  ⟨D, h0, fun K => let ⟨Z, e⟩ := h K; ⟨k K • Z, by rw [matrix_lift_int_smul, ← e, smul_comm]⟩⟩
theorem has_normalized_inverse_data.exi_106 (h : has_normalized_inverse_data X) : has_normalized_inverse_data fun K => -X K := by simpa using h.point_condition_zsmul fun _ => -1
theorem has_normalized_inverse_data.fg_adjoin_and_is_transcendence_basis (h : has_normalized_inverse_data X) (h' : has_normalized_inverse_data X') : has_normalized_inverse_data fun K => X K - X' K := by simpa only [sub_eq_add_neg] using h.add h'.exi_106
theorem has_normalized_inverse_data.hol_100 (h : has_normalized_inverse_data X) {E : ℕ} (hE : 0 < E) : has_normalized_inverse_data fun K => (E : ℂ)⁻¹ • X K :=
  let ⟨D, h0, h⟩ := h
  ⟨D * E, by positivity, fun K => (h K).imp fun Z e => by
    rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (by exact_mod_cast hE.ne'), e]⟩
theorem has_normalized_inverse_data.mul [Fintype b] (h : has_normalized_inverse_data X) (h' : has_normalized_inverse_data Y) : has_normalized_inverse_data fun K => X K * Y K := by
  obtain ⟨D, h0, h⟩ := h
  obtain ⟨D', h1, h'⟩ := h'
  refine ⟨D * D', by positivity, fun K => ?_⟩
  obtain ⟨Z, e⟩ := h K
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨Z * Z', by simp only [matrix_lift_mul, ← e, ← e', Matrix.smul_mul, Matrix.mul_smul, Nat.cast_mul, smul_smul, mul_comm]⟩
theorem normalized_inverse_const_of_sub {A : Matrix a b ℂ} (h : WeightedIrreducibilityBounds fun K => A - X K) (h' : has_normalized_inverse_data X) : has_normalized_inverse_data fun _ => A := by
  obtain ⟨K, h0, h⟩ := h 1 one_pos
  obtain ⟨Z, e⟩ := h K h0 dvd_rfl
  obtain ⟨D, hD, h⟩ := h'.add (integer_matrix_lift_condition fun _ => Z)
  refine ⟨D, hD, fun _ => (h K).imp fun Z' e' => ?_⟩
  rw [← e', show A = X K + prime_ideal_matrix_lift Z by simpa [sub_eq_iff_eq_add'] using e]
theorem prime_power_coordinate_bound {A B : ℕ → Matrix a b ℤ} (h : ∀ K, 0 < K → integer_matrix_congruence K (A K) (B K)) : WeightedIrreducibilityBounds fun K => prime_ideal_matrix_lift (A K) - prime_ideal_matrix_lift (B K) :=
  fun N hN => ⟨N, hN, fun K p q => by
    choose Z int_109 using fun i j => (Int.natCast_dvd_natCast.2 q).trans (h K p i j)
    exact ⟨Matrix.of Z, by beta_reduce; rw [← prime_matrix_lift_sub]; ext i j; simp [prime_ideal_matrix_lift, int_109, -Matrix.sub_apply]⟩⟩
theorem matrix_congruence_of_lift_eq {A B Z : Matrix a b ℤ} {N : ℕ} (h : prime_ideal_matrix_lift A - prime_ideal_matrix_lift B = (N : ℂ) • prime_ideal_matrix_lift Z) : integer_matrix_congruence N A B := fun i j =>
  ⟨Z i j, Int.cast_injective (α := ℂ) (by simpa [prime_ideal_matrix_lift] using congrFun (congrFun h i) j)⟩
theorem WeightedIrreducibilityBounds.exists_bounded_local_ideal_expansion {A : Matrix a b ℂ} (h : WeightedIrreducibilityBounds fun _ => A) : A = 0 := by
  obtain ⟨K, h0, h1⟩ := h 1 one_pos
  obtain ⟨Z, rfl⟩ := h1 K h0 dvd_rfl
  ext i j
  have : Z i j = 0 := int_eq_zero_of_all_pos_dvd fun N hN => by
    obtain ⟨K, h0, h1⟩ := h N hN
    obtain ⟨Z', e⟩ := h1 K h0 dvd_rfl
    exact ⟨Z' i j, Int.cast_injective (α := ℂ) (by simpa [prime_ideal_matrix_lift] using congrFun (congrFun e i) j)⟩
  simp [prime_ideal_matrix_lift, this]
end

def theta_transform_condition (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ scale_eq_1 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) : Prop :=
  ∀ (N : ℕ) (y p q : ι → ℂ) (a b : ℂ), 0 < N → arithmetic_compatibility_of_three_comparisons y → arithmetic_compatibility_of_three_comparisons p → arithmetic_compatibility_of_three_comparisons q → theta_conjugation_relation Ω σ Θ scale_eq_1 u (2 * N) y p a →
    theta_conjugation_relation Ω σ Θ scale_eq_1 u (2 * N) y q b → ∃ v ∈ adjoint_orbit_functions ι, q = p + (2 * N : ℂ) • v ∧ b = a * ex (-(N * exists_integral_adjoint_separator Ω v p))
omit [DecidableEq ρ] in
theorem quadratic_block_mul_vec (p q : Matrix ι ρ ℂ) (m : ρ → ℂ) : m ⬝ᵥ (pᵀ * com_124 Ω * q) *ᵥ m = exists_integral_adjoint_separator Ω (p *ᵥ m) (q *ᵥ m) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, exists_integral_adjoint_separator]
theorem compare_approximate_root_translations {χ₁ χ₂ h_arg_6346 h_arg_8724 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' h_arg_6338 : Matrix ι ι ℝ} {h_arg_10458 h_arg_14000 h_arg_541 h_arg_850 : (ι → ℂ) → ℂ}
    {u₁ finite_index_system_data : ℕ → Matrix ι ι ℤ} (D₁ : ApproximateRootTranslations Ω χ₁ J₁ h_arg_10458) (D₂ : ApproximateRootTranslations Ω χ₂ J₂ h_arg_14000) (D₁' : ApproximateRootTranslations Ω h_arg_6346 J₁' h_arg_541)
    (D₂' : ApproximateRootTranslations Ω h_arg_8724 h_arg_6338 h_arg_850) (h₁ : ThetaConjugacySystem Ω σ h_arg_10458 h_arg_541 u₁) (h₂ : ThetaConjugacySystem Ω σ h_arg_14000 h_arg_850 finite_index_system_data) {κ₁ κ₂ : ℂ}
    (v₁ : Val σ h_arg_10458 h_arg_541 u₁ κ₁) (v₂ : Val σ h_arg_14000 h_arg_850 finite_index_system_data κ₂) (paired_splitting_comparison : theta_transform_condition Ω σ h_arg_14000 h_arg_850 finite_index_system_data) {A A' : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (blo_104 : bifiltration_and_deriv_compatibility_of_over A * J₁ = J₂ * bifiltration_and_deriv_compatibility_of_over A) (hB : A'ᵀ * Ω * A' = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → ConjugatePeriodLattice N (finite_index_system_data N * A) (A' * u₁ N)) {v v' w w' b : Matrix ι ρ ℂ} {s s' t t' c : Matrix ρ ρ ℂ}
    {γ β : Matrix ι ι ℂ} (hγ : γ = (D : ℂ)⁻¹ • com_124 A) (hβ : β = (D : ℂ)⁻¹ • com_124 A') (h_arg_2879 : represents_uniformized_map v') (h_loc_7057 : represents_uniformized_map w) (signed_coordinate_entry_1 : represents_uniformized_map w')
    (hb : has_normalized_inverse_data fun _ => b) (hc : has_normalized_inverse_data fun _ => c) (hw : w = γ * v + b)
    (ht : ∀ m, m ⬝ᵥ t *ᵥ m = m ⬝ᵥ (s + c - bᵀ * com_124 Ω * (γ * v)) *ᵥ m) {k : ℕ → ℤ}
    (hk : ∀ K : ℕ, 0 < K → σ (ex (1 / K)) = ex (k K / K)) {B B' : ℕ → Matrix ι ρ ℤ} {C C' : ℕ → Matrix ρ ρ ℤ}
    (l₁ : theta_matrix_compatibility Ω σ h_arg_10458 h_arg_541 u₁ κ₁ v v' s s' B C) (l₂ : theta_matrix_compatibility Ω σ h_arg_14000 h_arg_850 finite_index_system_data κ₂ w w' t t' B' C') {Δ : ℕ → Matrix ρ ρ ℂ}
    (hΔ : ∀ K, Δ K = t' - s' + (w' - β * v')ᵀ * com_124 Ω * (β * (v' - prime_ideal_matrix_lift (B K))) + prime_ideal_matrix_lift (C K) +
      (prime_ideal_matrix_lift (B' K))ᵀ * com_124 Ω * (com_124 (finite_index_system_data K) * b) - (k K : ℂ) • c - prime_ideal_matrix_lift (C' K)) :
    (WeightedIrreducibilityBounds fun K => w' - β * v' - (prime_ideal_matrix_lift (B' K) + com_124 (finite_index_system_data K) * b - β * prime_ideal_matrix_lift (B K))) ∧ WeightedIrreducibilityBounds fun K => Δ K + (Δ K)ᵀ := by
  obtain ⟨N₀, h0, H⟩ := approximate_root_translation_comparison D₁ D₂ D₁' D₂' h₁ h₂ v₁ v₂ hD hA blo_104 hB link
  obtain ⟨d, hd, hb⟩ := hb
  obtain ⟨d', hd', hc⟩ := hc
  obtain ⟨b₀, hb⟩ := hb 0
  obtain ⟨c₀, hc⟩ := hc 0
  have F := D₁.form
  have sβ := complex_quadratic_matrix_scale hD hB
  rw [← hβ] at sβ
  have rβ : represents_uniformized_map β := fun i j => by simp [hβ, complexify_quadratic_matrix_apply]
  have main : ∀ N K : ℕ, 0 < N → 0 < K → 2 * (2 * (N * (d * d')) * N₀) ^ 2 ∣ K → ∀ m, (N : ℂ) • m ∈ adjoint_orbit_functions ρ →
      (∃ l ∈ adjoint_orbit_functions ι, (w' - β * v' - (prime_ideal_matrix_lift (B' K) + com_124 (finite_index_system_data K) * b - β * prime_ideal_matrix_lift (B K))) *ᵥ m = (N : ℂ) • l) ∧
        ex (m ⬝ᵥ Δ K *ᵥ m / 2) = 1 := fun N K hN hK h_loc_17015 m hm => by
    have z : ∀ {a : Type} (x : Matrix a ρ ℂ) (x₀) (e e' : ℕ), (e : ℂ) • x = prime_ideal_matrix_lift x₀ →
        ((N * (e * e') : ℕ) : ℂ) • x *ᵥ m ∈ adjoint_orbit_functions a := fun x x₀ e e' h => by
      have := nat_smul_mem_adjoint_orbit e' (scaled_lift_mul_vec_mem x₀ hm)
      rw [← h, smul_mulVec, smul_smul, smul_smul] at this
      convert this using 2; push_cast; ring
    have analytic_action_of_algebraic_data := z b b₀ d d' hb
    have zc := z c c₀ d' d hc
    rw [mul_comm d'] at zc
    have hM : 0 < N * (d * d') := by positivity
    have integral_exponent_matrix : N ∣ N * (d * d') := Dvd.intro _ rfl
    generalize N * (d * d') = M at *
    replace hm := smul_mem_of_dvd integral_exponent_matrix hm
    have d2 : 2 * (2 * M) ^ 2 ∣ K := (linear_factor_sq_dvd_of_double_root (Dvd.intro _ rfl)).trans h_loc_17015
    have d1 : M ∣ 2 * M := Dvd.intro_left _ rfl
    have matrix_map_mul_1 := bounded_ideal_neighborhood.commute_or_bounded_common_multiple ⟨M, hM, hm⟩
    have p1 := (H (2 * M) _ _ _ (by omega) (l₁ _ K hK h_loc_17015 m (smul_mem_of_dvd (d1.mul_right _) hm))).trdeg_of_independent_coordinate_polynomials h₂ F (by omega)
      (smul_mem_of_dvd d1 analytic_action_of_algebraic_data)
    obtain ⟨ν, hν, h_loc_12029⟩ := (h₂.cyclotomic_exponents_compatible _ _ hK d2).complex_matrix_vector_shift (linear_factor_sq_dvd_of_double_root d1) analytic_action_of_algebraic_data
    have adjoint_conjugate_bracket_coordinates := smul_mul_vec_mem_of_integral (finite_index_system_data (2 * (2 * M) ^ 2)) analytic_action_of_algebraic_data
    rw [← smul_mulVec, ← smul_mulVec, ← hγ, ← hβ, mulVec_mulVec m γ, ← add_mulVec, ← hw] at p1
    obtain ⟨l, hl, e1, e2⟩ := paired_splitting_comparison M _ _ _ _ _ hM (h_loc_7057.exi_110 matrix_map_mul_1) ((rβ.exi_110 ((h_arg_2879.fg_adjoin_and_is_transcendence_basis (represents_uniformized_map_int_cast _)).exi_110 matrix_map_mul_1)).add (bounded_ideal_neighborhood.commute_or_bounded_common_multiple ⟨M, hM, adjoint_conjugate_bracket_coordinates⟩))
      ((signed_coordinate_entry_1.fg_adjoin_and_is_transcendence_basis (represents_uniformized_map_int_cast _)).exi_110 matrix_map_mul_1) p1 (l₂ _ K hK d2 m (smul_mem_of_dvd d1 hm))
    have h_le_8102 := scaled_lift_mul_vec_mem (B' K) hm
    obtain ⟨n₁, h1⟩ := adjoint_separator_integral Ω hl h_le_8102
    obtain ⟨n₂, h2⟩ := adjoint_separator_integral Ω hl adjoint_conjugate_bracket_coordinates
    obtain ⟨n₃, h3⟩ := adjoint_separator_integral Ω hν h_le_8102
    have s1 : σ (ex (m ⬝ᵥ t *ᵥ m / 2)) = σ (ex (m ⬝ᵥ s *ᵥ m / 2)) * ex (k K * (m ⬝ᵥ c *ᵥ m) / 2) *
        σ (ex (-exists_integral_adjoint_separator Ω (b *ᵥ m) ((γ * v) *ᵥ m) / 2)) := by
      rw [← galois_ex_half_dot_product hK ((linear_factor_sq_dvd_of_double_root d1).trans d2) (hk K hK) hm zc, ← map_mul, ← map_mul, ← determinant_product_equations_add, ← determinant_product_equations_add, ht, sub_mulVec,
        add_mulVec, dotProduct_sub, dotProduct_add, quadratic_block_mul_vec]
      congr 2; ring
    have alg : ∀ {E E' G H I a a' : ℂ}, a ≠ 0 → a' ≠ 0 →
        κ₂ * ex E / (a * ex I * a') = κ₁ * ex E' / a * κ₂ / κ₁ * ex G / a' * ex H → ex E = ex (E' + G + H + I) :=
      fun {E E' G H I a a'} p q h => by
        have := ex_pow_succ_ne_zero I
        have := v₁.1
        have := v₂.1
        simp only [determinant_product_equations_add]; field_simp at h; linear_combination h
    rw [s1] at e2
    obtain ⟨n, hn⟩ := exp_ad_and_neg_eq (alg ((map_ne_zero σ).2 (ex_pow_succ_ne_zero _)) ((map_ne_zero σ).2 (ex_pow_succ_ne_zero _)) e2)
    have def_101 : exists_integral_adjoint_separator Ω (prime_ideal_matrix_lift (B K) *ᵥ m) (v' *ᵥ m) = exists_integral_adjoint_separator Ω (β *ᵥ prime_ideal_matrix_lift (B K) *ᵥ m) (β *ᵥ v' *ᵥ m) := by rw [quadratic_pairing_congruence, sβ, exists_integral_adjoint_separator]
    rw [def_101] at hn
    simp only [hΔ, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, quadratic_block_mul_vec] at hn e1 ⊢
    simp only [← mulVec_mulVec, sub_mulVec, mulVec_sub] at hn e1 ⊢
    rw [sub_eq_iff_eq_add.1 e1] at hn ⊢
    rw [h_loc_12029] at hn h2 ⊢
    generalize β *ᵥ v' *ᵥ m = V at *
    generalize β *ᵥ prime_ideal_matrix_lift (B K) *ᵥ m = X at *
    generalize prime_ideal_matrix_lift (B' K) *ᵥ m = Y at *
    generalize com_124 (finite_index_system_data K) *ᵥ b *ᵥ m = Z at *
    obtain ⟨e, rfl⟩ := integral_exponent_matrix
    refine ⟨⟨_, nat_smul_mem_adjoint_orbit (2 * e) (add_mem hl hν), by push_cast; module⟩, (ex_eq_of_sub_even (n + n₁ - n₂ + n₃) ?_).trans ex_zero_2⟩
    have c1 := F.commute_local_parameter_pow Y l
    have c2 := F.commute_local_parameter_pow Y ν
    have curve_point_vanishing_of_fiber_hypotheses := F.self Y
    have integer_ring_criterion_of_saturation := F.self X
    simp only [exists_integral_adjoint_separator, mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at hn h1 h2 h3 c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation ⊢
    push_cast at hn h1 h2 h3 ⊢
    linear_combination hn + h1 - h2 + h3 - N * e * c1 - N * e * c2 - curve_point_vanishing_of_fiber_hypotheses / 2 + integer_ring_criterion_of_saturation / 2
  refine ⟨fun N hN => ⟨2 * (2 * (N * (d * d')) * N₀) ^ 2, by positivity, fun K hK hd => ?_⟩,
    fun N hN => ⟨2 * (2 * (N * (d * d')) * N₀) ^ 2, by positivity, fun K hK hd => ?_⟩⟩
  · choose l hl e using fun j => (main N K hN hK hd _ (nat_smul_mem_adjoint_orbit N (integer_frequency_mem (Pi.single j 1)))).1
    choose z hz using hl
    refine ⟨(Matrix.of z)ᵀ, ?_⟩
    ext i j
    have := congrFun (e j) i
    rw [← hz] at this
    simpa [mulVec, dotProduct, int_family_apply, Pi.single_apply, prime_ideal_matrix_lift] using this
  · choose z hz using exists_even_multiple_symmetrization hN fun m hm => (main N K hN hK hd m hm).2
    exact ⟨(2 : ℤ) • Matrix.of z, by ext i j; simp [prime_ideal_matrix_lift, hz, -zsmul_eq_mul]; ring⟩

def assemble_complex_blocks (Ω : Matrix ι ι ℤ) (γ : Matrix ι ι ℂ) (b : Matrix ι ρ ℂ) (c : Matrix ρ ρ ℂ) : lie_word_functional_list ι ρ ℂ :=
  block_matrix_data γ b (-(bᵀ * com_124 Ω * γ)) 1 (c - (2 : ℂ)⁻¹ • (bᵀ * com_124 Ω * b))
omit [DecidableEq ι] in
theorem block_matrix_mul {R : Type} [CommRing R] (a a' : Matrix ι ι R) (b b' : Matrix ι ρ R) (q q' : Matrix ρ ι R) (k k' : R)
    (c c' : Matrix ρ ρ R) : block_matrix_data a b q k c * block_matrix_data a' b' q' k' c' =
      block_matrix_data (a * a') (a * b' + b) (q * a' + k • q') (k * k') (q * b' + k • c' + c) := by
  ext (i | i | i) (j | j | j) <;> simp [block_matrix_data, mul_apply, one_apply, add_assoc]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem block_matrix_difference_bounds {a a' : ℕ → Matrix ι ι ℂ} {b b' : ℕ → Matrix ι ρ ℂ} {q q' : ℕ → Matrix ρ ι ℂ} {k : ℕ → ℂ}
    {c c' : ℕ → Matrix ρ ρ ℂ} (h1 : WeightedIrreducibilityBounds fun K => a K - a' K) (h2 : WeightedIrreducibilityBounds fun K => b K - b' K) (h3 : WeightedIrreducibilityBounds fun K => q K - q' K)
    (h4 : WeightedIrreducibilityBounds fun K => c K - c' K) :
    WeightedIrreducibilityBounds fun K => block_matrix_data (a K) (b K) (q K) (k K) (c K) - block_matrix_data (a' K) (b' K) (q' K) (k K) (c' K) := fun N hN => by
  obtain ⟨K₁, p1, h1⟩ := h1 N hN
  obtain ⟨K₂, p2, h2⟩ := h2 N hN
  obtain ⟨K₃, projection_eq_of_bracket_eq_zero, h3⟩ := h3 N hN
  obtain ⟨padic_subfield, transpose_mul_form_eq_form_mul, h4⟩ := h4 N hN
  refine ⟨K₁ * K₂ * (K₃ * padic_subfield), by positivity, fun K p d => ?_⟩
  obtain ⟨Z₁, e1⟩ := h1 K p (((Dvd.intro _ rfl).mul_right _).trans d)
  obtain ⟨Z₂, e2⟩ := h2 K p (((Dvd.intro_left _ rfl).mul_right _).trans d)
  obtain ⟨Z₃, spe_100⟩ := h3 K p (((Dvd.intro _ rfl).mul_left _).trans d)
  obtain ⟨h_arg_657, finite_prime_condition_of_max_valuation_diff⟩ := h4 K p (((Dvd.intro_left _ rfl).mul_left _).trans d)
  refine ⟨fromBlocks Z₁ (fromCols 0 Z₂) (fromRows Z₃ 0) (fromBlocks 0 h_arg_657 0 0), ?_⟩
  ext (i | i | i) (j | j | j) <;> first
    | exact congrFun (congrFun e1 i) j | exact congrFun (congrFun e2 i) j | exact congrFun (congrFun spe_100 i) j
    | exact congrFun (congrFun finite_prime_condition_of_max_valuation_diff i) j | simp [block_matrix_data, prime_ideal_matrix_lift]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem normalized_inverse_block_matrix {a : ℕ → Matrix ι ι ℂ} {b : ℕ → Matrix ι ρ ℂ} {q : ℕ → Matrix ρ ι ℂ} {c : ℕ → Matrix ρ ρ ℂ}
    (h1 : has_normalized_inverse_data a) (h2 : has_normalized_inverse_data b) (h3 : has_normalized_inverse_data q) (h4 : has_normalized_inverse_data c) : has_normalized_inverse_data fun K => block_matrix_data (a K) (b K) (q K) 1 (c K) := by
  obtain ⟨K₁, p1, h1⟩ := h1
  obtain ⟨K₂, p2, h2⟩ := h2
  obtain ⟨K₃, projection_eq_of_bracket_eq_zero, h3⟩ := h3
  obtain ⟨padic_subfield, transpose_mul_form_eq_form_mul, h4⟩ := h4
  refine ⟨K₁ * K₂ * K₃ * padic_subfield, by positivity, fun K => ?_⟩
  obtain ⟨Z₁, e1⟩ := h1 K
  obtain ⟨Z₂, e2⟩ := h2 K
  obtain ⟨Z₃, spe_100⟩ := h3 K
  obtain ⟨h_arg_657, finite_prime_condition_of_max_valuation_diff⟩ := h4 K
  simp only [← Matrix.ext_iff, prime_ideal_matrix_lift, map_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff
  refine ⟨fromBlocks ((K₂ * K₃ * padic_subfield : ℤ) • Z₁) (fromCols 0 ((K₁ * K₃ * padic_subfield : ℤ) • Z₂)) (fromRows ((K₁ * K₂ * padic_subfield : ℤ) • Z₃) 0)
    (fromBlocks (diagonal fun _ => K₁ * K₂ * K₃ * padic_subfield) ((K₁ * K₂ * K₃ : ℤ) • h_arg_657) 0 (diagonal fun _ => K₁ * K₂ * K₃ * padic_subfield)), ?_⟩
  ext (i | i | i) (j | j | j) <;> simp [block_matrix_data, prime_ideal_matrix_lift, -zsmul_eq_mul, ← e1, ← e2, ← spe_100, ← finite_prime_condition_of_max_valuation_diff, one_apply, diagonal_apply] <;> ring
theorem normalized_inverse_complexify (Z : ℕ → Matrix ι ι ℤ) : has_normalized_inverse_data fun K => com_124 (Z K) := integer_matrix_lift_condition Z
theorem normalized_inverse_of_complex_blocks {γ : ℕ → Matrix ι ι ℂ} {b : ℕ → Matrix ι ρ ℂ} {c : ℕ → Matrix ρ ρ ℂ} (h1 : has_normalized_inverse_data γ) (h2 : has_normalized_inverse_data b) (h3 : has_normalized_inverse_data c) :
    has_normalized_inverse_data fun K => assemble_complex_blocks Ω (γ K) (b K) (c K) :=
  normalized_inverse_block_matrix h1 h2 ((h2.T.mul (normalized_inverse_complexify fun _ => Ω)).mul h1).exi_106
    (h3.fg_adjoin_and_is_transcendence_basis (by simpa using ((h2.T.mul (normalized_inverse_complexify fun _ => Ω)).mul h2).hol_100 two_pos))
theorem intertwining_condition.cont_diff_at_smul_fderiv_apply {Θ scale_eq_1 : (ι → ℂ) → ℂ} {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {U : ℕ → lie_word_functional_list ι ρ ℤ}
    (M : intertwining_condition Ω σ Θ scale_eq_1 v v' s s' U) (F : CommonFormallyEtaleHypersurfaceChart Ω) {k : ℕ → ℤ} (hk : ∀ K : ℕ, 0 < K → σ (ex (1 / K)) = ex (k K / K)) :
    (WeightedIrreducibilityBounds fun K => com_124 (U K) - block_matrix_data (com_124 (U K).toBlocks₁₁) (prime_ideal_matrix_lift (index_matrix (U K)))
      (-((prime_ideal_matrix_lift (index_matrix (U K)))ᵀ * com_124 Ω * com_124 (U K).toBlocks₁₁)) (k K) (prime_ideal_matrix_lift (analytic_index_matrix (U K)))) ∧
    (WeightedIrreducibilityBounds fun K => (com_124 (U K).toBlocks₁₁)ᵀ * com_124 Ω * com_124 (U K).toBlocks₁₁ - (k K : ℂ) • com_124 Ω) ∧
    WeightedIrreducibilityBounds fun K => prime_ideal_matrix_lift (analytic_index_matrix (U K)) - (prime_ideal_matrix_lift (analytic_index_matrix (U K)))ᵀ + (prime_ideal_matrix_lift (index_matrix (U K)))ᵀ * com_124 Ω * prime_ideal_matrix_lift (index_matrix (U K)) := by
  choose! l a b c d using fun K (hK : 0 < K) => M.exists_extension_matrix_data F hK
  have e := fun K hK => zmod_eq_of_exponential_eq hK ((a K hK).symm.trans (hk K hK))
  refine ⟨(prime_power_coordinate_bound (B := fun K => integral_block_form Ω _ _ (k K) _) fun K hK => conjugate_period_lattice_iff_local.2 ((conjugate_period_lattice_iff_local.1 (b K hK)).trans ?_)).congr
    fun K _ => by rw [← complexify_integral_block_form]; rfl, (prime_power_coordinate_bound (B := fun K => k K • Ω) fun K hK =>
      conjugate_period_lattice_iff_local.2 ((conjugate_period_lattice_iff_local.1 (c K hK)).trans ?_)).congr fun K _ => by rw [matrix_lift_mul, matrix_lift_mul, matrix_lift_int_smul]; rfl,
    (prime_power_coordinate_bound d).congr fun K _ => by rw [prime_matrix_lift_sub, matrix_lift_neg, matrix_lift_mul, matrix_lift_mul, sub_neg_eq_add]; rfl⟩
  · simp only [integral_block_form, lie_representation_comparison, map_matrix_mul_2, eq_intCast, e K hK]
  · rw [lie_representation_zsmul, lie_representation_zsmul, e K hK]
theorem root_translation_comparison {χ₁ χ₂ h_arg_6346 h_arg_8724 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' h_arg_6338 : Matrix ι ι ℝ} {h_arg_10458 h_arg_14000 h_arg_541 h_arg_850 : (ι → ℂ) → ℂ}
    (D₁ : ApproximateRootTranslations Ω χ₁ J₁ h_arg_10458) (D₂ : ApproximateRootTranslations Ω χ₂ J₂ h_arg_14000) (D₁' : ApproximateRootTranslations Ω h_arg_6346 J₁' h_arg_541) (D₂' : ApproximateRootTranslations Ω h_arg_8724 h_arg_6338 h_arg_850)
    (F₂ : ThetaSeparation Ω h_arg_14000) (F₂' : ThetaSeparation Ω h_arg_850) {v v' w w' b b' : Matrix ι ρ ℂ} {s s' t t' c c' : Matrix ρ ρ ℂ}
    {U₁ U₂ : ℕ → lie_word_functional_list ι ρ ℤ} (M₁ : intertwining_condition Ω σ h_arg_10458 h_arg_541 v v' s s' U₁) (M₂ : intertwining_condition Ω σ h_arg_14000 h_arg_850 w w' t t' U₂)
    {A A' : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (blo_104 : bifiltration_and_deriv_compatibility_of_over A * J₁ = J₂ * bifiltration_and_deriv_compatibility_of_over A)
    (hB : A'ᵀ * Ω * A' = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → ConjugatePeriodLattice N ((U₂ N).toBlocks₁₁ * A) (A' * (U₁ N).toBlocks₁₁)) {γ β : Matrix ι ι ℂ}
    (hγ : γ = (D : ℂ)⁻¹ • com_124 A) (hβ : β = (D : ℂ)⁻¹ • com_124 A') (h_arg_2879 : represents_uniformized_map v') (h_loc_7057 : represents_uniformized_map w) (signed_coordinate_entry_1 : represents_uniformized_map w')
    (hb : has_normalized_inverse_data fun _ => b) (hc : has_normalized_inverse_data fun _ => c) (sc : c.IsSymm) (sc' : c'.IsSymm) (hw : w = γ * v + b)
    (ht : t = s + (c + (2 : ℂ)⁻¹ • ((γ * v)ᵀ * com_124 Ω * b - bᵀ * com_124 Ω * (γ * v)))) (hw' : w' = β * v' + b')
    (ht' : t' = s' + (c' + (2 : ℂ)⁻¹ • ((β * v')ᵀ * com_124 Ω * b' - b'ᵀ * com_124 Ω * (β * v')))) :
    (has_normalized_inverse_data fun _ => b') ∧ (has_normalized_inverse_data fun _ => c') ∧ WeightedIrreducibilityBounds fun K => com_124 (U₂ K) * assemble_complex_blocks Ω γ b c - assemble_complex_blocks Ω β b' c' * com_124 (U₁ K) := by
  have F := D₁.form
  obtain ⟨κ₁, V₁⟩ := M₁.am.val
  obtain ⟨κ₂, V₂⟩ := M₂.am.val
  obtain ⟨v₁, h₁, l₁⟩ := M₁.period_embedding_of_projective_criterion D₁' V₁
  obtain ⟨v₂, h₂, l₂⟩ := M₂.period_embedding_of_projective_criterion D₂' V₂
  choose! k hk using fun K (hK : 0 < K) => automorphism_preserves_roots σ hK
  have S : ThetaTranslationData Ω σ h_arg_14000 h_arg_850 _ κ₂ := ⟨⟨_, _, D₂⟩, ⟨_, _, D₂'⟩, h₂, v₂, F₂, F₂'⟩
  obtain ⟨e₃, h_loc_13579⟩ := compare_approximate_root_translations D₁ D₂ D₁' D₂' h₁ h₂ v₁ v₂ (fun N _ _ _ _ _ hN => S.lift_unique_of_jacobian hN) hD hA blo_104 hB link hγ hβ h_arg_2879 h_loc_7057 signed_coordinate_entry_1
    hb hc hw (fun m => by
      simp only [ht, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, quadratic_block_mul_vec,
        smul_eq_mul]
      linear_combination (1 / 2) * F.commute_local_parameter_pow (b *ᵥ m) ((γ * v) *ᵥ m)) hk l₁ l₂ fun _ => rfl
  obtain ⟨n₁, -, f₁⟩ := M₁.cont_diff_at_smul_fderiv_apply F hk
  obtain ⟨n₂, e₄, f₂⟩ := M₂.cont_diff_at_smul_fderiv_apply F hk
  have e₁ : WeightedIrreducibilityBounds fun K => com_124 (U₂ K).toBlocks₁₁ * γ - β * com_124 (U₁ K).toBlocks₁₁ :=
    ((prime_power_coordinate_bound link).hol_100 hD).congr fun K _ => by rw [hγ, hβ, matrix_lift_mul, matrix_lift_mul, smul_sub, mul_smul_comm, smul_mul_assoc]; rfl
  have h_loc_25101 : has_normalized_inverse_data fun _ : ℕ => γ := hγ ▸ (normalized_inverse_complexify fun _ => A).hol_100 hD
  have h_loc_14979 : has_normalized_inverse_data fun _ : ℕ => β := hβ ▸ (normalized_inverse_complexify fun _ => A').hol_100 hD
  have sβ : ∀ {a : Type} (Z : Matrix ι a ℂ), βᵀ * (com_124 Ω * (β * Z)) = com_124 Ω * Z := fun Z => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hβ, complex_quadratic_matrix_scale hD hB]
  have hO : (com_124 Ω)ᵀ = -com_124 Ω := by rw [← complexify_transpose_1, F.ad_kernel_stable, map_neg]
  have unit_subspace := normalized_inverse_complexify fun _ => Ω
  have bu := normalized_inverse_complexify fun K => (U₁ K).toBlocks₁₁
  have h_loc_2271 := normalized_inverse_complexify fun K => (U₂ K).toBlocks₁₁
  have variable_degree_and_coeff_sum_le := integer_matrix_lift_condition fun K => index_matrix (U₁ K)
  have index_scale := integer_matrix_lift_condition fun K => index_matrix (U₂ K)
  have bounded_constant := integer_matrix_lift_condition fun K => analytic_index_matrix (U₁ K)
  have relation_factorial_bound := integer_matrix_lift_condition fun K => analytic_index_matrix (U₂ K)
  simp only [hw', ht', add_sub_cancel_left] at e₃ h_loc_13579
  have transform_root_certificate := index_scale.add (h_loc_2271.mul hb)
  have mixed_anticommutator := normalized_inverse_const_of_sub e₃ (transform_root_certificate.fg_adjoin_and_is_transcendence_basis (h_loc_14979.mul variable_degree_and_coeff_sum_le))
  have h_loc_15367 := mixed_anticommutator.add (h_loc_14979.mul variable_degree_and_coeff_sum_le)
  have h_loc_15660 : WeightedIrreducibilityBounds fun K => (-((prime_ideal_matrix_lift (index_matrix (U₂ K)))ᵀ * com_124 Ω * com_124 (U₂ K).toBlocks₁₁) * b +
      (k K : ℂ) • (c - (2 : ℂ)⁻¹ • (bᵀ * com_124 Ω * b)) + prime_ideal_matrix_lift (analytic_index_matrix (U₂ K))) -
      (-(b'ᵀ * com_124 Ω * β) * prime_ideal_matrix_lift (index_matrix (U₁ K)) + (1 : ℂ) • prime_ideal_matrix_lift (analytic_index_matrix (U₁ K)) + (c' - (2 : ℂ)⁻¹ • (b'ᵀ * com_124 Ω * b'))) :=
    ((((((h_loc_13579.fg_adjoin_and_is_transcendence_basis ((e₃.T.mul unit_subspace).mul h_loc_15367)).fg_adjoin_and_is_transcendence_basis ((transform_root_certificate.T.mul unit_subspace).mul_mem_ideal_smul_subalgebra e₃)).add f₁).fg_adjoin_and_is_transcendence_basis f₂).fg_adjoin_and_is_transcendence_basis
      ((hb.T.mul_mem_ideal_smul_subalgebra e₄).mul hb)).hol_100 two_pos).exi_106.congr fun K _ => by
      simp only [transpose_add, transpose_sub, transpose_mul, transpose_smul, transpose_transpose, hO, sc.eq, sc'.eq,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc, sβ, Nat.cast_ofNat]
      module
  have mat_110 : ∀ {X : ℕ → Matrix ρ ρ ℂ}, has_normalized_inverse_data X → has_normalized_inverse_data fun K => (2 : ℂ)⁻¹ • X K := fun h => by simpa using h.hol_100 two_pos
  have h_loc_19123 : has_normalized_inverse_data fun _ : ℕ => c' := normalized_inverse_const_of_sub (h_loc_15660.exi_106.congr fun K _ => by module)
    (((((((index_scale.T.mul unit_subspace).mul h_loc_2271).exi_106.mul hb).add ((hc.fg_adjoin_and_is_transcendence_basis (mat_110 ((hb.T.mul unit_subspace).mul hb))).point_condition_zsmul k)).add relation_factorial_bound).fg_adjoin_and_is_transcendence_basis
      ((((mixed_anticommutator.T.mul unit_subspace).mul h_loc_14979).exi_106.mul variable_degree_and_coeff_sum_le).add bounded_constant)).add (mat_110 ((mixed_anticommutator.T.mul unit_subspace).mul mixed_anticommutator)))
  refine ⟨mixed_anticommutator, h_loc_19123, (((n₂.mul (normalized_inverse_of_complex_blocks h_loc_25101 hb hc)).fg_adjoin_and_is_transcendence_basis ((normalized_inverse_of_complex_blocks h_loc_14979 mixed_anticommutator h_loc_19123).mul_mem_ideal_smul_subalgebra n₁)).add (block_matrix_difference_bounds (k := fun K => k K) e₁
    (e₃.exi_106.congr fun K _ => ?_) ((((((e₃.T.mul unit_subspace).mul h_loc_14979).mul bu).fg_adjoin_and_is_transcendence_basis ((transform_root_certificate.T.mul unit_subspace).mul_mem_ideal_smul_subalgebra e₁)).add
      ((hb.T.mul_mem_ideal_smul_subalgebra e₄).mul h_loc_25101)).congr fun K _ => ?_) h_loc_15660)).congr fun K _ => by
      rw [sub_mul, mul_sub, assemble_complex_blocks, assemble_complex_blocks, block_matrix_mul, block_matrix_mul, mul_one, one_mul, sub_sub_sub_comm, sub_add_cancel]⟩
  · module
  · simp only [transpose_add, transpose_sub, transpose_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, sβ]
    module

end SiegelGeometry.number_field_prime_condition_16
