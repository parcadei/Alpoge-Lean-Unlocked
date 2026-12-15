module
public import P.SiegelTransformActionLaws_M48005

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix

variable {g M : ℕ}

def integral_block_transform (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks γ.toBlocks₂₂ (-γ.toBlocks₂₁) (-γ.toBlocks₁₂) γ.toBlocks₁₁

def matrix_characteristic (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j)
    fun j => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j

def integral_characteristic_vector (c : Der_100 g M) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => ((c.1 j : ℕ) : ℤ)) fun j => ((c.2 j : ℕ) : ℤ)

def integer_residue (hM : 0 < M) (x : ℤ) : Fin M :=
  ⟨(x % M).toNat, by
    have := Int.emod_lt_of_pos x (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

def residue_vector (hM : 0 < M) (v : Fin g ⊕ Fin g → ℤ) : Der_100 g M :=
  (fun j => integer_residue hM (v (Sum.inl j)), fun j => integer_residue hM (v (Sum.inr j)))

def transform_rank_conditions (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hM : 0 < M)
    (c : Der_100 g M) : Der_100 g M :=
  residue_vector hM
    (integral_block_transform γ *ᵥ integral_characteristic_vector c + ((M / 2 : ℕ) : ℤ) • matrix_characteristic γ)

theorem fin_residue_cast_eq_emod (hM : 0 < M) (x : ℤ) : (((integer_residue hM x : Fin M) : ℕ) : ℤ) = x % M := by
  simp only [integer_residue]
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (by exact_mod_cast hM.ne'))

theorem residue_representative_apply_1 (hM : 0 < M) (v : Fin g ⊕ Fin g → ℤ) :
    integral_characteristic_vector (residue_vector hM v) = fun i => v i % M := by
  funext i
  rcases i with j | j <;>
    simp only [integral_characteristic_vector, residue_vector, Sum.elim_inl, Sum.elim_inr,
      fin_residue_cast_eq_emod]

theorem characteristic_representative_bounds (c : Der_100 g M) (i : Fin g ⊕ Fin g) :
    0 ≤ integral_characteristic_vector c i ∧ integral_characteristic_vector c i < M := by
  rcases i with j | j <;> simp only [integral_characteristic_vector, Sum.elim_inl, Sum.elim_inr] <;>
    exact ⟨by positivity, by exact_mod_cast Fin.isLt _⟩

theorem characteristic_vector_injective :
    Function.Injective (integral_characteristic_vector : Der_100 g M → Fin g ⊕ Fin g → ℤ) := by
  intro c₁ c₂ h
  refine Prod.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
  · have := congrFun h (Sum.inl j)
    simp only [integral_characteristic_vector, Sum.elim_inl] at this
    exact_mod_cast this
  · have := congrFun h (Sum.inr j)
    simp only [integral_characteristic_vector, Sum.elim_inr] at this
    exact_mod_cast this

theorem symplectic_dual_eq_neg_conjugate (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    integral_block_transform γ = -(J (Fin g) ℤ * γ * J (Fin g) ℤ) := by
  conv_rhs => rw [← fromBlocks_toBlocks γ]
  simp [integral_block_transform, J, fromBlocks_multiply, fromBlocks_neg]

theorem symplectic_dual_mul_transpose {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) : integral_block_transform γ * γᵀ = 1 := by
  have h := SymplecticGroup.mem_iff.mp hγ
  calc integral_block_transform γ * γᵀ = -(J (Fin g) ℤ * (γ * J (Fin g) ℤ * γᵀ)) := by
        simp only [symplectic_dual_eq_neg_conjugate, Matrix.neg_mul, Matrix.mul_assoc]
    _ = 1 := by rw [h, J_squared, neg_neg]

theorem transpose_mul_symplectic_dual {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) : γᵀ * integral_block_transform γ = 1 :=
  mul_eq_one_comm.mp (symplectic_dual_mul_transpose hγ)

private theorem mul_vec_mod_eq {ι : Type*} [Fintype ι] {m : ℤ} (N : Matrix ι ι ℤ)
    {v w : ι → ℤ} (h : ∀ i, v i ≡ w i [ZMOD m]) (i : ι) :
    (N *ᵥ v) i ≡ (N *ᵥ w) i [ZMOD m] := by
  rw [Int.modEq_iff_dvd]
  simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (h j)) _

private theorem congruence_of_dual_mul_vec {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {m : ℤ} {v w : Fin g ⊕ Fin g → ℤ}
    (h : ∀ i, (integral_block_transform γ *ᵥ v) i ≡ (integral_block_transform γ *ᵥ w) i [ZMOD m])
    (i : Fin g ⊕ Fin g) : v i ≡ w i [ZMOD m] := by
  have := mul_vec_mod_eq γᵀ h i
  rwa [mulVec_mulVec, mulVec_mulVec, transpose_mul_symplectic_dual hγ, one_mulVec,
    one_mulVec] at this

theorem characteristic_action_injective {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) :
    Function.Injective (transform_rank_conditions γ hM) := by
  intro c₁ c₂ h
  apply characteristic_vector_injective
  have h' := congrArg integral_characteristic_vector h
  simp only [transform_rank_conditions, residue_representative_apply_1] at h'
  funext i
  have orbit_height : integral_characteristic_vector c₁ i ≡ integral_characteristic_vector c₂ i [ZMOD M] :=
    congruence_of_dual_mul_vec hγ (fun k => Int.ModEq.add_right_cancel' _ (congrFun h' k)) i
  have h₁ := characteristic_representative_bounds c₁ i
  have h₂ := characteristic_representative_bounds c₂ i
  unfold Int.ModEq at orbit_height
  rwa [Int.emod_eq_of_lt h₁.1 h₁.2, Int.emod_eq_of_lt h₂.1 h₂.2] at orbit_height

def symplectic_rank_equiv {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) : Der_100 g M ≃ Der_100 g M :=
  Equiv.ofBijective _ (characteristic_action_injective hγ hM).bijective_of_finite

theorem symplectic_actions_eq {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) (c : Der_100 g M) :
    symplectic_rank_equiv hγ hM c = transform_rank_conditions γ hM c := rfl


def split_lattice_indices (w : Fin g ⊕ Fin g → ℤ) : (Fin g → ℕ) × (Fin g → ℕ) :=
  (fun j => (w (Sum.inl j)).toNat, fun j => (w (Sum.inr j)).toNat)

def paired_coeff_vector (e : (Fin g → ℕ) × (Fin g → ℕ)) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => (e.1 j : ℤ)) fun j => (e.2 j : ℤ)

def transform_exponent_pair (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (e : (Fin g → ℕ) × (Fin g → ℕ)) : (Fin g → ℕ) × (Fin g → ℕ) :=
  split_lattice_indices fun i => (integral_block_transform γ *ᵥ paired_coeff_vector e) i % 2

private theorem paired_coeff_of_nonneg {w : Fin g ⊕ Fin g → ℤ} (hw : ∀ i, 0 ≤ w i) :
    paired_coeff_vector (split_lattice_indices w) = w := by
  funext i
  rcases i with j | j <;> simp only [paired_coeff_vector, split_lattice_indices, Sum.elim_inl, Sum.elim_inr] <;>
    exact Int.toNat_of_nonneg (hw _)

private theorem decode_paired_coeff_vector (e : (Fin g → ℕ) × (Fin g → ℕ)) :
    split_lattice_indices (paired_coeff_vector e) = e := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp [split_lattice_indices, paired_coeff_vector]

private theorem paired_coeff_vector_bounds {e : (Fin g → ℕ) × (Fin g → ℕ)}
    (he : e ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (i : Fin g ⊕ Fin g) : 0 ≤ paired_coeff_vector e i ∧ paired_coeff_vector e i < 2 := by
  rcases i with j | j
  · simp only [paired_coeff_vector, Sum.elim_inl]
    exact ⟨by positivity, by exact_mod_cast (he j).1⟩
  · simp only [paired_coeff_vector, Sum.elim_inr]
    exact ⟨by positivity, by exact_mod_cast (he j).2⟩

private theorem paired_coeff_eq_of_congruent {e e' : (Fin g → ℕ) × (Fin g → ℕ)}
    (he : e ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (lie_bracket_eq_zero_of_ne : e' ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (h : ∀ i, paired_coeff_vector e i ≡ paired_coeff_vector e' i [ZMOD 2]) : e = e' := by
  rw [← decode_paired_coeff_vector e, ← decode_paired_coeff_vector e']
  congr 1
  funext i
  have h₁ := paired_coeff_vector_bounds he i
  have h₂ := paired_coeff_vector_bounds lie_bracket_eq_zero_of_ne i
  have := h i
  unfold Int.ModEq at this
  omega

theorem bij_on_binary_characteristics {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    Set.BijOn (transform_exponent_pair γ) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2}
      {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2} := by
  have hmaps : ∀ w : Fin g ⊕ Fin g → ℤ,
      split_lattice_indices (fun i => w i % 2) ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} := by
    intro w j
    simp only [split_lattice_indices]
    constructor <;> omega
  have hnn : ∀ (w : Fin g ⊕ Fin g → ℤ) (i : Fin g ⊕ Fin g), 0 ≤ w i % 2 := fun w i => by omega
  refine ⟨fun e _ => hmaps _, fun e he e' lie_bracket_eq_zero_of_ne h => ?_, fun e he => ?_⟩
  · apply paired_coeff_eq_of_congruent he lie_bracket_eq_zero_of_ne
    refine congruence_of_dual_mul_vec hγ fun i => ?_
    have := congrArg paired_coeff_vector h
    simp only [transform_exponent_pair, paired_coeff_of_nonneg (hnn _)] at this
    exact congrFun this i
  · refine ⟨split_lattice_indices fun i => (γᵀ *ᵥ paired_coeff_vector e) i % 2, hmaps _, ?_⟩
    apply paired_coeff_eq_of_congruent (hmaps _) he
    intro i
    simp only [paired_coeff_of_nonneg (hnn _)]
    have h₁ : (integral_block_transform γ *ᵥ fun i => (γᵀ *ᵥ paired_coeff_vector e) i % 2) i ≡
        (integral_block_transform γ *ᵥ (γᵀ *ᵥ paired_coeff_vector e)) i [ZMOD 2] :=
      mul_vec_mod_eq _ (fun k => Int.mod_modEq _ _) i
    rw [mulVec_mulVec, symplectic_dual_mul_transpose hγ, one_mulVec] at h₁
    exact (Int.mod_modEq _ _).trans h₁

def reduce_lattice_vector (M : ℕ) (v : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℤ :=
  fun i => 4 * v i / M % 2

theorem characteristic_multiindices_eq_decode (c : Der_100 g M) :
    characteristic_multiindices M c = split_lattice_indices (reduce_lattice_vector M (integral_characteristic_vector c)) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp only [characteristic_multiindices, split_lattice_indices, reduce_lattice_vector, integral_characteristic_vector, Sum.elim_inl,
      Sum.elim_inr] <;>
    · rw [← Int.toNat_natCast (_ / M % 2)]
      congr 1

theorem theta_index_iff_dvd_four_mul (c : Der_100 g M) :
    theta_index_condition M c ↔ ∀ i, (M : ℤ) ∣ 4 * integral_characteristic_vector c i := by
  simp only [theta_index_condition, Sum.forall, integral_characteristic_vector, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    exact ⟨fun j => by exact_mod_cast (h j).1, fun j => by exact_mod_cast (h j).2⟩
  · intro h j
    exact ⟨by exact_mod_cast h.1 j, by exact_mod_cast h.2 j⟩

theorem theta_index_action_compatibility {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : 0 < M) (h2 : 2 ∣ M) {c : Der_100 g M} (hc : theta_index_condition M c) :
    theta_index_condition M (transform_rank_conditions γ hM c) ∧
      characteristic_multiindices M (transform_rank_conditions γ hM c) = transform_exponent_pair γ (characteristic_multiindices M c) := by
  rw [theta_index_iff_dvd_four_mul] at hc ⊢
  set v := integral_characteristic_vector c
  set L := integral_block_transform γ
  set s := matrix_characteristic γ
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h_loc_13404 : (M : ℤ) = 2 * ((M / 2 : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' h2).symm
  set q : Fin g ⊕ Fin g → ℤ := fun i => 4 * v i / M
  have hq : ∀ i, 4 * v i = M * q i := fun i => (Int.mul_ediv_cancel' (hc i)).symm
  have h_loc_13970 : ∀ i, 4 * (L *ᵥ v) i = M * (L *ᵥ q) i := by
    intro i
    have h4 : (4 : ℤ) • v = (M : ℤ) • q := funext fun k => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hq k
    have := congrFun (congrArg (L *ᵥ ·) h4) i
    rw [mulVec_smul, mulVec_smul] at this
    simpa only [Pi.smul_apply, smul_eq_mul] using this
  have hv' : ∀ i, integral_characteristic_vector (transform_rank_conditions γ hM c) i =
      ((L *ᵥ v) i + ((M / 2 : ℕ) : ℤ) * s i) % M := by
    intro i
    simp only [transform_rank_conditions, residue_representative_apply_1, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, L, v, s]
  have hlo_102 : ∀ i, 4 * integral_characteristic_vector (transform_rank_conditions γ hM c) i =
      M * ((L *ᵥ q) i + 2 * s i - 4 * (((L *ᵥ v) i + ((M / 2 : ℕ) : ℤ) * s i) / M)) := by
    intro i
    rw [hv', Int.emod_def]
    linear_combination h_loc_13970 i - 2 * s i * h_loc_13404
  refine ⟨fun i => ⟨_, hlo_102 i⟩, ?_⟩
  rw [characteristic_multiindices_eq_decode, characteristic_multiindices_eq_decode, transform_exponent_pair,
    paired_coeff_of_nonneg (fun i => by simp only [reduce_lattice_vector]; omega)]
  congr 1
  funext i
  simp only [reduce_lattice_vector]
  rw [hlo_102 i, Int.mul_ediv_cancel_left _ hM'.ne']
  have h₁ : (L *ᵥ fun i => q i % 2) i ≡ (L *ᵥ q) i [ZMOD 2] :=
    mul_vec_mod_eq _ (fun k => Int.mod_modEq _ _) i
  unfold Int.ModEq at h₁
  change _ = (L *ᵥ fun i => q i % 2) i % 2
  omega

theorem admissible_rank_indices_map {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) (h2 : 2 ∣ M)
    (T : Finset (Der_100 g M)) (hT : admissible_rank_indices M T) :
    admissible_rank_indices M (T.map (symplectic_rank_equiv hγ hM).toEmbedding) := by
  obtain ⟨hq, hbij⟩ := hT
  have hΦ := bij_on_binary_characteristics hγ
  have hact := fun c (hc : c ∈ T) => theta_index_action_compatibility (γ := γ) hM h2 (hq c hc)
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hx
    exact (hact c hc).1
  · intro x hx
    rw [Finset.coe_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    simp only [Equiv.coe_toEmbedding, symplectic_actions_eq, (hact c hc).2]
    exact hΦ.mapsTo (hbij.mapsTo hc)
  · intro x hx y hy hxy
    rw [Finset.coe_map] at hx hy
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨d, hd, rfl⟩ := hy
    simp only [Equiv.coe_toEmbedding, symplectic_actions_eq, (hact c hc).2,
      (hact d hd).2] at hxy ⊢
    rw [hbij.injOn hc hd (hΦ.injOn (hbij.mapsTo hc) (hbij.mapsTo hd) hxy)]
  · intro e he
    obtain ⟨e', lie_bracket_eq_zero_of_ne, rfl⟩ := hΦ.surjOn he
    obtain ⟨c, hc, rfl⟩ := hbij.surjOn lie_bracket_eq_zero_of_ne
    refine ⟨symplectic_rank_equiv hγ hM c, ?_, ?_⟩
    · rw [Finset.coe_map]
      exact ⟨c, hc, rfl⟩
    · rw [symplectic_actions_eq, (hact c hc).2]

end w_arith.AbelianHeights_1
