import P.ResidueMatrixCondition_M90018

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.FiniteMatrix_6
open Matrix
open Fintype (card)

def PeriodGrowthBounds (R : Type) [Ring R] : Prop := ∀ (δ : ℕ) (x y : R), 0 < δ → δ • x = δ • y → x = y

theorem real_period_growth_bounds : PeriodGrowthBounds ℝ := fun δ x y hδ h => by
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hδ.ne') h

theorem period_growth_of_interpolation (int_109 : multivariate_polynomial_condition_3) : PeriodGrowthBounds compatible_residues := fun δ x y hδ h => by
  refine sub_eq_zero.mp (int_109.2.1 δ _ (by exact_mod_cast hδ.ne') ?_)
  rw [smul_sub, natCast_zsmul, natCast_zsmul, h, sub_self]

section alg
variable {κ ι : Type} {R : Type} [Ring R]

theorem matrix_eq_of_nsmul_eq (hR : PeriodGrowthBounds R) {X Y : Matrix κ ι R} {δ : ℕ} (hδ : 0 < δ) (h : δ • X = δ • Y) : X = Y := by
  ext i j; exact hR δ _ _ hδ (by simpa using congrFun (congrFun h i) j)

theorem local_parameter_nsmul_2 (δ : ℕ) (a : Matrix κ ι ℤ) : local_parameter R (δ • a) = δ • local_parameter R a := by ext; simp

theorem local_parameter_one_1 [DecidableEq ι] : local_parameter R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, one_apply]

theorem local_parameter_transpose (a : Matrix κ ι ℤ) : local_parameter R aᵀ = (local_parameter R a)ᵀ := rfl

theorem local_parameter_mul_eq_smul [Fintype κ] [DecidableEq ι] {a : Matrix ι κ ℤ} {T : Matrix κ ι ℤ} {δ : ℕ} (h : a * T = δ • 1) :
    local_parameter R a * local_parameter R T = δ • 1 := by rw [← local_parameter_mul, h, local_parameter_nsmul_2, local_parameter_one_1]

variable [Fintype ι] [Fintype κ]

theorem scaled_inverse_intertwines (hR : PeriodGrowthBounds R) {A : Matrix κ ι R} {A' : Matrix ι κ R} {J : Matrix ι ι R} {J' : Matrix κ κ R}
    {δ : ℕ} (hδ : 0 < δ) [DecidableEq ι] [DecidableEq κ] (h1 : A' * A = δ • 1) (h2 : A * A' = δ • 1)
    (hc : A * J = J' * A) : A' * J' = J * A' := by
  refine matrix_eq_of_nsmul_eq hR hδ ?_
  calc δ • (A' * J') = A' * J' * (A * A') := by rw [h2, Matrix.mul_smul, Matrix.mul_one]
    _ = A' * (A * J) * A' := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = δ • (J * A') := by rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

theorem complex_structure_of_intertwining (hR : PeriodGrowthBounds R) {A : Matrix κ ι R} {A' : Matrix ι κ R} {J : Matrix ι ι R} {J' : Matrix κ κ R}
    {δ : ℕ} (hδ : 0 < δ) [DecidableEq ι] [DecidableEq κ] (h1 : A' * A = δ • 1) (hc : A * J = J' * A) (blo_104 : J' * J' = -1) :
    J * J = -1 := by
  refine matrix_eq_of_nsmul_eq hR hδ ?_
  calc δ • (J * J) = A' * (A * J) * J := by
        rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
    _ = A' * (J' * J') * A := by
        rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, hc]; simp only [Matrix.mul_assoc]
    _ = δ • (-1) := by rw [blo_104, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, h1, smul_neg]

theorem weighted_homogeneous_aeval {μ : Type} [Fintype μ] {A : Matrix κ ι R} {B : Matrix ι μ R} {J₁ : Matrix μ μ R}
    {J : Matrix ι ι R} {J' : Matrix κ κ R} (hB : B * J₁ = J * B) (hA : A * J = J' * A) :
    A * B * J₁ = J' * (A * B) := by
  rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

end alg

section int
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem mul_eq_smul_one_comm {A B : Matrix ι ι ℤ} {δ : ℕ} (hδ : 0 < δ) (h : A * B = δ • 1) : B * A = δ • 1 := by
  have hd : A.det ≠ 0 := by
    intro h0
    have := congrArg det h
    rw [det_mul, h0, zero_mul, ← Nat.cast_smul_eq_nsmul ℤ, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (by exact_mod_cast hδ.ne') this.symm
  have e1 : A.det • (B * A) = A.det • (δ • (1 : Matrix ι ι ℤ)) := by
    calc A.det • (B * A) = (A.adjugate * A) * (B * A) := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = A.adjugate * (A * B) * A := by simp only [Matrix.mul_assoc]
      _ = A.det • (δ • (1 : Matrix ι ι ℤ)) := by
          rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, adjugate_mul, smul_comm]
  ext i j
  exact mul_left_cancel₀ hd (by simpa only [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun e1 i) j)

theorem scaled_inverse_commutes (hc : card ι = card κ) {T : Matrix κ ι ℤ} {a : Matrix ι κ ℤ} {δ : ℕ} (hδ : 0 < δ)
    (h : a * T = δ • 1) : T * a = δ • 1 := by
  let e := Fintype.equivOfCardEq hc
  have h1 : a.submatrix id e * T.submatrix e id = δ • 1 := by
    rw [submatrix_mul_equiv, h, submatrix_id_id]
  have h2 := mul_eq_smul_one_comm hδ h1
  rw [← submatrix_mul T a e id e Function.bijective_id] at h2
  ext i j
  have := congrFun (congrFun h2 (e.symm i)) (e.symm j)
  simpa [one_apply] using this

end int

section blocks
variable {ι κ : Type}

theorem local_parameter_relation {R : Type} [Ring R] (A : Matrix ι ι ℤ) (D : Matrix κ κ ℤ) :
    local_parameter R (fromBlocks A 0 0 D) = fromBlocks (local_parameter R A) 0 0 (local_parameter R D) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp

theorem positive_definite_block_diagonal [Fintype ι] [Fintype κ] {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hD.1) fun x hx => ?_
  have key : star x ⬝ᵥ (fromBlocks A 0 0 D *ᵥ x) = star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
      star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
    simp [dotProduct, Fintype.sum_sum_type, fromBlocks_mulVec]
  rw [key]
  by_cases ha : x ∘ Sum.inl = 0
  · have hb : x ∘ Sum.inr ≠ 0 := fun hb => hx (by
      funext i; rcases i with i | i
      exacts [congrFun ha i, congrFun hb i])
    rw [ha]; simpa using hD.dotProduct_mulVec_pos hb
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos ha) (hD.posSemidef.dotProduct_mulVec_nonneg _)

end blocks

section sys
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem local_parameter_intertwines_1 {L : DerivationEmbeddingInvariance Γ ι} {L' : DerivationEmbeddingInvariance Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ local_parameter ℝ a * L.j = L'.j * local_parameter ℝ a ∧ ∀ s ∈ Δ, local_parameter compatible_residues a * L.ρ s = L'.ρ s * local_parameter compatible_residues a :=
  Iff.rfl

theorem witt_sum_block_matrix (L : DerivationEmbeddingInvariance Γ ι) (L' : DerivationEmbeddingInvariance Γ κ) : (L.pol_100 L').j = fromBlocks L.j 0 0 L'.j := rfl
theorem sum_representation_block_diagonal (L : DerivationEmbeddingInvariance Γ ι) (L' : DerivationEmbeddingInvariance Γ κ) (s : Γ) : (L.pol_100 L').ρ s = fromBlocks (L.ρ s) 0 0 (L'.ρ s) := rfl

theorem exists_nsmul_mem_lattice_span (int_109 : multivariate_polynomial_condition_3) (L : DerivationEmbeddingInvariance Γ ι) (L' : DerivationEmbeddingInvariance Γ κ) (Δ : Subgroup Γ) : IsSaturated_1 (Hom L L' Δ) := by
  unfold IsSaturated_1
  intro m a hm ha
  rw [local_parameter_intertwines_1] at ha ⊢
  simp only [local_parameter_nsmul_2, Matrix.smul_mul, Matrix.mul_smul] at ha
  exact ⟨matrix_eq_of_nsmul_eq real_period_growth_bounds hm ha.1, fun s hs => matrix_eq_of_nsmul_eq (period_growth_of_interpolation int_109) hm (ha.2 s hs)⟩

theorem theta_residue_refl (L : DerivationEmbeddingInvariance Γ ι) : bounded_trace_orthogonal_approximation L L := by
  unfold bounded_trace_orthogonal_approximation point_set_degree_condition
  exact ⟨rfl, 1, local_parameter_intertwines_1.2 ⟨by rw [local_parameter_one_1, Matrix.one_mul, Matrix.mul_one],
    fun s _ => by rw [local_parameter_one_1, Matrix.one_mul, Matrix.mul_one]⟩, 1, one_pos, 1, by simp⟩

theorem theta_residue_symm (int_109 : multivariate_polynomial_condition_3) {L : DerivationEmbeddingInvariance Γ ι} {L' : DerivationEmbeddingInvariance Γ κ} (h : bounded_trace_orthogonal_approximation L L') : bounded_trace_orthogonal_approximation L' L := by
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  have hb := scaled_inverse_commutes hc hδ ha
  rw [local_parameter_intertwines_1] at hT
  unfold bounded_trace_orthogonal_approximation point_set_degree_condition
  exact ⟨hc.symm, a, local_parameter_intertwines_1.2 ⟨scaled_inverse_intertwines real_period_growth_bounds hδ (local_parameter_mul_eq_smul ha) (local_parameter_mul_eq_smul hb) hT.1,
    fun s _ => scaled_inverse_intertwines (period_growth_of_interpolation int_109) hδ (local_parameter_mul_eq_smul ha) (local_parameter_mul_eq_smul hb) (hT.2 s (Subgroup.mem_top s))⟩,
    δ, hδ, T, hb⟩

theorem theta_residue_trans {L₁ L : DerivationEmbeddingInvariance Γ ι} {L' : DerivationEmbeddingInvariance Γ κ} (h₁ : bounded_trace_orthogonal_approximation L₁ L) (h : bounded_trace_orthogonal_approximation L L') : bounded_trace_orthogonal_approximation L₁ L' := by
  obtain ⟨_, T₁, hT₁, δ₁, hδ₁, a₁, ha₁⟩ := h₁
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  rw [local_parameter_intertwines_1] at hT₁ hT
  unfold bounded_trace_orthogonal_approximation point_set_degree_condition
  refine ⟨hc, T * T₁, local_parameter_intertwines_1.2 ⟨?_, fun s hs => ?_⟩, δ * δ₁, Nat.mul_pos hδ hδ₁, a₁ * a, ?_⟩
  · rw [local_parameter_mul]; exact weighted_homogeneous_aeval hT₁.1 hT.1
  · rw [local_parameter_mul]; exact weighted_homogeneous_aeval (hT₁.2 s hs) (hT.2 s hs)
  · calc a₁ * a * (T * T₁) = a₁ * (a * T) * T₁ := by simp only [Matrix.mul_assoc]
      _ = (δ * δ₁) • 1 := by
        rw [ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ha₁, mul_smul]

theorem generated_degree_bound_transfer {L : DerivationEmbeddingInvariance Γ ι} {L' : DerivationEmbeddingInvariance Γ κ} (h : bounded_trace_orthogonal_approximation L L') (χ : Γ → compatible_residues) (hp : GeneratedDegreeBound χ L') :
    GeneratedDegreeBound χ L := by
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  obtain ⟨E', hj, ⟨number_field_polynomial_4, double_block_equiv_1⟩, specialize_rename_eq_aeval⟩ := hp
  rw [local_parameter_intertwines_1] at hT
  unfold GeneratedDegreeBound PositiveTraceInvolution is_compatible_complex_structure
  refine ⟨Tᵀ * E' * T, complex_structure_of_intertwining real_period_growth_bounds hδ (local_parameter_mul_eq_smul ha) hT.1 hj, ⟨?_, ?_⟩, fun s => ?_⟩
  · simp [transpose_mul, number_field_polynomial_4, Matrix.mul_assoc]
  · have hj2 : L.jᵀ * (local_parameter ℝ T)ᵀ = (local_parameter ℝ T)ᵀ * L'.jᵀ := by
      rw [← transpose_mul, ← transpose_mul, hT.1]
    have e : L.jᵀ * local_parameter ℝ (Tᵀ * E' * T) = (local_parameter ℝ T)ᴴ * (L'.jᵀ * local_parameter ℝ E') * local_parameter ℝ T := by
      calc L.jᵀ * local_parameter ℝ (Tᵀ * E' * T) = L.jᵀ * (local_parameter ℝ T)ᵀ * local_parameter ℝ E' * local_parameter ℝ T := by
            rw [local_parameter_mul, local_parameter_mul, local_parameter_transpose]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hj2, conjTranspose_eq_transpose_of_trivial]; simp only [Matrix.mul_assoc]
    have inj : Function.Injective (local_parameter ℝ T).mulVec := by
      intro v w hvw
      have := congrArg (local_parameter ℝ a *ᵥ ·) hvw
      simp only [mulVec_mulVec, local_parameter_mul_eq_smul ha, smul_mulVec, one_mulVec] at this
      exact funext fun i => real_period_growth_bounds δ _ _ hδ (by simpa using congrFun this i)
    rw [e]; exact double_block_equiv_1.conjTranspose_mul_mul_same inj
  · have h1 := hT.2 s (Subgroup.mem_top s)
    have h2 : (L.ρ s)ᵀ * (local_parameter compatible_residues T)ᵀ = (local_parameter compatible_residues T)ᵀ * (L'.ρ s)ᵀ := by
      rw [← transpose_mul, ← transpose_mul, h1]
    calc (L.ρ s)ᵀ * local_parameter compatible_residues (Tᵀ * E' * T) * L.ρ s
        = (L.ρ s)ᵀ * (local_parameter compatible_residues T)ᵀ * local_parameter compatible_residues E' * (local_parameter compatible_residues T * L.ρ s) := by
          rw [local_parameter_mul, local_parameter_mul, local_parameter_transpose]; simp only [Matrix.mul_assoc]
      _ = (local_parameter compatible_residues T)ᵀ * ((L'.ρ s)ᵀ * local_parameter compatible_residues E' * L'.ρ s) * local_parameter compatible_residues T := by
          rw [h2, h1]; simp only [Matrix.mul_assoc]
      _ = χ s • local_parameter compatible_residues (Tᵀ * E' * T) := by
          rw [specialize_rename_eq_aeval s, Matrix.mul_smul, Matrix.smul_mul, local_parameter_mul, local_parameter_mul, local_parameter_transpose]

theorem theta_residue_direct_sum {L L₁ : DerivationEmbeddingInvariance Γ ι} {L' L₁' : DerivationEmbeddingInvariance Γ κ} (h : bounded_trace_orthogonal_approximation L₁ L) (h' : bounded_trace_orthogonal_approximation L₁' L') :
    bounded_trace_orthogonal_approximation (L₁.pol_100 L₁') (L.pol_100 L') := by
  obtain ⟨_, T, hT, δ, hδ, a, ha⟩ := h
  obtain ⟨_, T', hT', δ', prime_measure_eq_3, a', ha'⟩ := h'
  rw [local_parameter_intertwines_1] at hT hT'
  unfold bounded_trace_orthogonal_approximation point_set_degree_condition
  refine ⟨rfl, fromBlocks T 0 0 T', local_parameter_intertwines_1.2 ⟨?_, fun s hs => ?_⟩, δ * δ', Nat.mul_pos hδ prime_measure_eq_3,
    fromBlocks (δ' • a) 0 0 (δ • a'), ?_⟩
  · rw [local_parameter_relation, witt_sum_block_matrix, witt_sum_block_matrix, fromBlocks_multiply, fromBlocks_multiply]; simp [hT.1, hT'.1]
  · rw [local_parameter_relation, sum_representation_block_diagonal, sum_representation_block_diagonal, fromBlocks_multiply, fromBlocks_multiply]; simp [hT.2 s hs, hT'.2 s hs]
  · have e1 : δ' • a * T = (δ * δ') • (1 : Matrix ι ι ℤ) := by
      rw [Matrix.smul_mul, ha, smul_smul, Nat.mul_comm]
    have e2 : δ • a' * T' = (δ * δ') • (1 : Matrix κ κ ℤ) := by rw [Matrix.smul_mul, ha', smul_smul]
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, e1, e2]
    rw [← fromBlocks_one, fromBlocks_smul]; simp only [smul_zero]

theorem positive_trace_involution_direct_sum {L : DerivationEmbeddingInvariance Γ ι} {L' : DerivationEmbeddingInvariance Γ κ} (χ : Γ → compatible_residues) (E : Matrix ι ι ℤ) (E' : Matrix κ κ ℤ)
    (h : PositiveTraceInvolution χ L E) (h' : PositiveTraceInvolution χ L' E') : PositiveTraceInvolution χ (L.pol_100 L') (fromBlocks E 0 0 E') := by
  obtain ⟨hj, ⟨number_field_polynomial_4, double_block_equiv_1⟩, specialize_rename_eq_aeval⟩ := h
  obtain ⟨hj', ⟨h_loc_3845, h_loc_16918⟩, h_arg_11926⟩ := h'
  unfold PositiveTraceInvolution is_compatible_complex_structure
  refine ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [witt_sum_block_matrix, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp [hj, hj']
  · rw [fromBlocks_transpose, number_field_polynomial_4, h_loc_3845, fromBlocks_neg]; simp
  · have e : (fromBlocks L.j 0 0 L'.j)ᵀ * (fromBlocks E 0 0 E').map (Int.cast : ℤ → ℝ) =
        fromBlocks (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) 0 0 (L'.jᵀ * E'.map (Int.cast : ℤ → ℝ)) := by
      rw [fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply]; simp
    rw [witt_sum_block_matrix, e]; exact positive_definite_block_diagonal double_block_equiv_1 h_loc_16918
  · rw [sum_representation_block_diagonal, local_parameter_relation, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
    simp [specialize_rename_eq_aeval s, h_arg_11926 s]

end sys
end TorsionPoints_1.P.FiniteMatrix_6

open TorsionPoints_1.P.FiniteMatrix_6 in
theorem TorsionPoints_1.P.modular_matrix_condition_of_polynomial_condition_1 (h_arg_3038 : TorsionPoints_1.multivariate_polynomial_condition_3) : TorsionPoints_1.residue_matrix_condition_6 := by
  unfold TorsionPoints_1.residue_matrix_condition_6 TorsionPoints_1.LieFactorIsomorphism
  intro Γ ι κ _ _ _ _ _ L L'
  exact ⟨fun Δ => exists_nsmul_mem_lattice_span h_arg_3038 L L' Δ, theta_residue_refl L,
    fun h => ⟨theta_residue_symm h_arg_3038 h, fun L₁ h₁ => theta_residue_trans h₁ h, fun χ hp => generated_degree_bound_transfer h χ hp⟩,
    fun L₁ L₁' h₁ h₁' => theta_residue_direct_sum h₁ h₁', fun χ E E' hE hle_121 => positive_trace_involution_direct_sum χ E E' hE hle_121⟩
