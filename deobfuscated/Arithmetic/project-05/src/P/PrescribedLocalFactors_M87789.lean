import P.ExistsChartForParameterFiber_M37351
import P.ExistsNormalizedGenericPoint_M31616

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def period_matrix_factor (Ω : Matrix ν ν ℂ) (A : Option ν → period_coordinate_space ν) : ℂ :=
  (of fun i j => period_coordinate_2 Ω (A i) j).det

def congruent_mod_valuation (n : ℕ) (a a' : period_coordinate_space ν) : Prop := ∃ l, a - a' = torsion_card_le_degree_pow n l

noncomputable def period_matrix_first_pivot_transform (i : ν) (Ω : Matrix ν ν ℂ) : Matrix ν ν ℂ := of fun j k =>
  if j = i then (if k = i then -1 else Ω i k) / Ω i i else if k = i then Ω j i / Ω i i
  else Ω j k - Ω j i * Ω i k / Ω i i

inductive SiegelGeneratorStep : Matrix ν ν ℂ → Matrix ν ν ℂ → Prop
  | translate (Ω : Matrix ν ν ℂ) (S : Matrix ν ν ℤ) (hS : S.IsSymm) : SiegelGeneratorStep Ω (Ω + S.map (↑))
  | rotate (Ω : Matrix ν ν ℂ) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) :
      SiegelGeneratorStep Ω ((U.map (↑))ᵀ * Ω * U.map (↑))
  | invert (Ω : Matrix ν ν ℂ) (i : ν) : SiegelGeneratorStep Ω (period_matrix_first_pivot_transform i Ω)

structure PhasedCongruenceEquiv (ν : Type) where
  map : period_coordinate_space ν ≃ period_coordinate_space ν
  phase : period_coordinate_space ν → ℂ
  map_relation_iff : ∀ n a a', congruent_mod_valuation n (map a) (map a') ↔ congruent_mod_valuation n a a'
  map_zero : congruent_mod_valuation 2 (map 0) 0
  norm_phase_eq_one_1 : ∀ a, ‖phase a‖ = 1
  phase_pow_eq_one : ∀ M l, Even M → phase (torsion_card_le_degree_pow M l) ^ (4 * M) = 1

def PhasedCongruenceEquiv.PrescribedLocalFactors (γ : PhasedCongruenceEquiv ν) (Ω Ω' : Matrix ν ν ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧
  (∀ a, theta_value_1 Ω a = c * γ.phase a * theta_value_1 Ω' (γ.map a)) ∧ ∀ A, period_matrix_factor Ω A ^ 4 =
    (c ^ (Fintype.card ν + 3) * (∏ i, γ.phase (A i)) * period_matrix_factor Ω' fun i => γ.map (A i)) ^ 4

def PhasedCongruenceEquiv.torsion_phase_transformation (γ : PhasedCongruenceEquiv ν) : Prop :=
  (∀ Ω, is_period_matrix Ω → ∃ Ω', is_period_matrix Ω' ∧ γ.PrescribedLocalFactors Ω Ω') ∧ ∀ Ω', is_period_matrix Ω' →
    ∃ Ω, is_period_matrix Ω ∧ γ.PrescribedLocalFactors Ω Ω'

def matrix_tolerance_condition (ε : ℝ) (Ω : Matrix ν ν ℂ) : Prop :=
  ∀ x : ν → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x

noncomputable def exists_pos_period_on (M : ℕ) (ξ : Sym2 ν → ℂ) : Matrix ν ν ℂ :=
  of fun i j => M ^ 2 * (ξ s(i, j) + if i = j then 2 * ξ s(i, i) + ∑ k, ξ s(i, k) else 0)

structure MatrixReductionDomain (N R : ℕ) (F : Set (Matrix ν ν ℂ)) : Prop where
  exi_130 : ∀ Ω ∈ F, is_period_matrix Ω
  reduce : ∀ Ω, is_period_matrix Ω → ∃ Ω' ∈ F, Relation.ReflTransGen SiegelGeneratorStep Ω Ω'
  reciprocal_radius_condition : ∀ Ω ∈ F, matrix_tolerance_condition (2 / R) Ω
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ (∀ Ω ∈ K, is_period_matrix Ω) ∧ ∀ Ω ∈ F, Ω.trace.im ≤ r →
    Ω ∈ K
  null : ∀ Ω ∈ F, ∃ b : paired_residue_indices ν N, 1 / 2 ≤ ‖theta_value_1 Ω (residue_period_coordinates b)‖
  decay : ∃ c C s t : ℝ, 0 < c ∧ 4 ^ Fintype.card ν * s < t ∧ ∀ Ω ∈ F,
    (∀ a, ∃ I : Option ν → paired_residue_indices ν N, c * Real.exp (-s * Ω.trace.im) ≤ ‖period_matrix_factor Ω fun i =>
      a + residue_period_coordinates (I i)‖) ∧
      ∃ q, congruent_mod_valuation 4 q 0 ∧ ∀ a, congruent_mod_valuation 2 a q → ‖theta_value_1 Ω a‖ ≤ C * Real.exp (-t * Ω.trace.im)
  projective_derivative_injective : ∀ Ω ∈ F, ∀ (c : ℂ) (Z : Matrix ν ν ℂ), Z.IsSymm →
    (∀ b : paired_residue_indices ν N, HasDerivAt (fun t : ℂ => theta_value_1 (Ω + t • Z) (residue_period_coordinates b))
      (c * theta_value_1 Ω (residue_period_coordinates b)) 0) → Z = 0

end

def local_factor_finite_matrix_condition : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), is_period_matrix Ω → ∀ a,
  period_coordinate_2 Ω a none = theta_value_1 Ω a ∧
  ∀ m j, period_coordinate_2 Ω (a + period_lattice_vector m) j = complex_phase (real_pairing a (period_lattice_vector m) +
    (m.1 ⬝ᵥ m.2 : ℤ)) * period_coordinate_2 Ω a j

def prescribed_local_factors_of_siegel_steps : Prop :=
  ∀ (g : ℕ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ), is_period_matrix Ω → Relation.ReflTransGen SiegelGeneratorStep Ω Ω' →
  ∃ γ : PhasedCongruenceEquiv (Fin g), γ.torsion_phase_transformation ∧ γ.PrescribedLocalFactors Ω Ω'

def exists_congruent_nonzero_automorphic_value : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), is_period_matrix Ω → ∀ q, ∃ a, congruent_mod_valuation 2 a q ∧
  theta_value_1 Ω a ≠ 0

def ResidueFieldSpecialization : Prop := ∃ N R : ℕ → ℕ, Computable N ∧ Computable R ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ R g ≠ 0 ∧ ∃ F : Set (Matrix (Fin g) (Fin g) ℂ), MatrixReductionDomain (N g) (R g) F

def derivation_tuple_condition : Prop := ∀ (g R : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), R ≠ 0 → matrix_tolerance_condition (1 / R) Ω →
  ∀ a j, ‖period_coordinate_2 Ω a j‖ ≤ (10 * R) ^ (g + 1)

def finite_matrix_estimate_6 : Prop := ∀ (g M : ℕ) (b : paired_residue_indices (Fin g) M) (j : Option (Fin g)),
  ArithmeticAnalysis.has_bounded_polynomial_representation_1 {ξ | is_period_matrix (exists_pos_period_on M ξ)} (2 * g + 2) fun ξ =>
    j.elim 1 (fun _ => (M : ℂ)) * period_coordinate_2 (exists_pos_period_on M ξ) (residue_period_coordinates b) j

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g M : ℕ} {ξ : Sym2 (Fin g) → ℂ}

theorem period_map_affine (ξ v : Sym2 (Fin g) → ℂ) (t : ℂ) :
    exists_pos_period_on M (ξ + t • v) = exists_pos_period_on M ξ + t • exists_pos_period_on M v := by
  ext i j
  simp only [exists_pos_period_on, of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  split_ifs <;> ring

theorem period_matrix_is_symm (ξ : Sym2 (Fin g) → ℂ) : (exists_pos_period_on M ξ).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  by_cases h : i = j
  · rw [h]
  · simp only [exists_pos_period_on, of_apply, ite_eq_right h, ite_eq_right (Ne.symm h), Sym2.eq_swap (a := j)]

private noncomputable def symmetric_matrix_linear_map (g M : ℕ) :
    (Sym2 (Fin g) → ℂ) →ₗ[ℂ] Matrix (Fin g) (Fin g) ℂ where
  toFun := exists_pos_period_on M
  map_add' ξ v := by simpa using period_map_affine ξ v 1
  map_smul' t v := by
    have h0 : exists_pos_period_on M (0 : Sym2 (Fin g) → ℂ) = 0 := by
      ext i j
      simp [exists_pos_period_on]
    simpa [h0] using period_map_affine (M := M) 0 v t

private theorem period_positive_iff :
    is_period_matrix (exists_pos_period_on M ξ) ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
      0 < x ⬝ᵥ (exists_pos_period_on M ξ).map Complex.im *ᵥ x := by
  refine ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨period_matrix_is_symm ξ, ?_⟩⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => by simpa using h x hx
  exact isHermitian_iff_isSymm.2 ((period_matrix_is_symm ξ).map _)

private theorem imaginary_quadratic_form_expansion (t : ℂ) (x : Fin g → ℝ) :
    x ⬝ᵥ (exists_pos_period_on M fun j => ξ j + t).map Complex.im *ᵥ x = x ⬝ᵥ (exists_pos_period_on M ξ).map Complex.im *ᵥ x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 2) * (x ⬝ᵥ x))) := by
  have e : (exists_pos_period_on M fun j => ξ j + t).map Complex.im = (exists_pos_period_on M ξ).map Complex.im +
      (t.im * M ^ 2) • (of (fun _ _ => 1) + ((g : ℝ) + 2) • (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    ext i j
    simp only [exists_pos_period_on, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply, one_apply,
      smul_eq_mul, hM,
      Complex.im_ofReal_mul, Finset.sum_add_distrib]
    split_ifs
    · simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul,
    dotProduct_add, dotProduct_smul, e1]
  simp only [smul_eq_mul]
  ring

theorem eq_zero_of_period_zero (hM : M ≠ 0) (h : exists_pos_period_on M ξ = 0) : ξ = 0 := by
  have hM' : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : ∀ i j, i ≠ j → ξ s(i, j) = 0 := fun i j hij => by
    simpa [exists_pos_period_on, hij, hM] using congrFun (congrFun h i) j
  funext e
  induction e using Sym2.ind with
  | h i j =>
    by_cases hij : i = j
    · subst hij
      have h2 := congrFun (congrFun h i) i
      simp only [exists_pos_period_on, of_apply, ite_true, Matrix.zero_apply] at h2
      rw [Finset.sum_eq_single i (fun k _ hk => h1 i k hk.symm) (by simp)] at h2
      have h3 := (mul_eq_zero.1 h2).resolve_left hM'
      rw [Pi.zero_apply]
      linear_combination h3 / 4
    · exact h1 i j hij

theorem exists_period_of_symmetric (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) :
    ∃ ξ, exists_pos_period_on M ξ = Ω := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  refine ⟨Sym2.lift ⟨fun i j => (if i = j then (Ω i i - ∑ k ∈ Finset.univ.erase i,
    Ω i k) / 4 else Ω i j) / M ^ 2,
    fun i j => ?_⟩, ?_⟩
  · by_cases hij : i = j
    · rw [hij]
    · simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), h.apply i j]
  · ext i j
    simp only [exists_pos_period_on, of_apply, Sym2.lift_mk]
    by_cases hij : i = j
    · subst hij
      have e : ∑ k ∈ Finset.univ.erase i,
          (if i = k then (Ω i i - ∑ k ∈ Finset.univ.erase i, Ω i k) / 4 else Ω i k) / (M : ℂ) ^ 2 =
          (∑ k ∈ Finset.univ.erase i, Ω i k) / M ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk).symm]
      rw [← Finset.add_sum_erase Finset.univ (fun k => (if i = k then _ else Ω i k) / (M : ℂ) ^ 2)
        (Finset.mem_univ i), e]
      simp only [ite_true]
      field_simp
      ring
    · simp only [ite_eq_right hij]
      field_simp
      ring

theorem is_open_period_locus : IsOpen {ξ : Sym2 (Fin g) → ℂ | is_period_matrix (exists_pos_period_on M ξ)} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) =>
    z.2 ⬝ᵥ (exists_pos_period_on M z.1).map Complex.im *ᵥ z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) => exists_pos_period_on M z.1 :=
      (symmetric_matrix_linear_map g M).continuous_of_finiteDimensional.comp continuous_fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec
      continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < x ⬝ᵥ (exists_pos_period_on M η).map Complex.im *ᵥ x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (period_positive_iff.1 h x (by rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine period_positive_iff.2 fun x hx => ?_
  have tendsto_inv_pow_at_top_zero : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left tendsto_inv_pow_at_top_zero).1 ((mul_pos_iff_of_pos_left tendsto_inv_pow_at_top_zero).1 h3)

theorem preconnected_period_domain :
    IsPreconnected {ξ : Sym2 (Fin g) → ℂ | is_period_matrix (exists_pos_period_on M ξ)} := by
  refine Convex.isPreconnected fun ξ hξ η hη a b ha hb hab => period_positive_iff.2 fun x hx => ?_
  have e : (exists_pos_period_on M (a • ξ + b • η)).map Complex.im =
      a • (exists_pos_period_on M ξ).map Complex.im + b • (exists_pos_period_on M η).map Complex.im := by
    have e1 : exists_pos_period_on M (a • ξ + b • η) = (a : ℂ) • exists_pos_period_on M ξ + (b : ℂ) • exists_pos_period_on M η := by
      have := (symmetric_matrix_linear_map g M).map_add ((a : ℂ) • ξ) ((b : ℂ) • η)
      rwa [map_smul, map_smul] at this
    rw [e1]
    ext i j
    simp
  rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact (convex_Ioi (0 : ℝ)) (period_positive_iff.1 hξ x hx) (period_positive_iff.1 hη x hx) ha hb hab

theorem compact_preimage_period_matrix (hM : M ≠ 0) {K : Set (Matrix (Fin g) (Fin g) ℂ)}
    (hK : IsCompact K) :
    IsCompact {ξ : Sym2 (Fin g) → ℂ | exists_pos_period_on M ξ ∈ K} := by
  exact ((symmetric_matrix_linear_map g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => eq_zero_of_period_zero hM h)).isCompact_preimage hK

theorem orbit_approximation_add (h : is_period_matrix (exists_pos_period_on M ξ)) {t : ℂ} (ht : 0 ≤ t.im) :
    is_period_matrix (exists_pos_period_on M fun j => ξ j + t) := by
  refine period_positive_iff.2 fun x hx => ?_
  rw [imaginary_quadratic_form_expansion]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (period_positive_iff.1 h x hx) (by positivity)

theorem matrix_tolerance_condition.exists_combined_theta_data {ε : ℝ} (hε : 0 < ε) (h : matrix_tolerance_condition ε (exists_pos_period_on M ξ)) :
    is_period_matrix (exists_pos_period_on M ξ) := by
  refine period_positive_iff.2 fun x hx => lt_of_lt_of_le (mul_pos hε ?_) (h x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem matrix_tolerance_condition.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (2 * g + 2) * R ≤ B)
    (h : matrix_tolerance_condition (2 / R) (exists_pos_period_on M ξ))
    {t : ℂ} (ht : t.im = -1 / B) : matrix_tolerance_condition (1 / R) (exists_pos_period_on M fun j => ξ j + t) := by
  intro x
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero hR)
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : (∑ i, x i) ^ 2 ≤ g * (x ⬝ᵥ x) := by
    simpa [dotProduct, sq] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have h3 : (M : ℝ) ^ 2 * (2 * g + 2) / B ≤ 1 / R := by
    rcases Nat.eq_zero_or_pos B with rfl | h0
    · simp
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 h0) hR', one_mul]
      exact_mod_cast hB
  have h4 : (M : ℝ) ^ 2 * ((∑ i, x i) ^ 2 + (g + 2) * (x ⬝ᵥ x)) / B ≤ 1 / R * (x ⬝ᵥ x) :=
    calc _ ≤ (M : ℝ) ^ 2 * ((2 * g + 2) * (x ⬝ᵥ x)) / B := by
          gcongr
          linarith
      _ = (M : ℝ) ^ 2 * (2 * g + 2) / B * (x ⬝ᵥ x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 h1
  rw [imaginary_quadratic_form_expansion, ht]
  have h5 := h x
  have e : (2 : ℝ) / R = 1 / R + 1 / R := by ring
  rw [e, add_mul] at h5
  rw [div_mul_eq_mul_div (-1 : ℝ), neg_one_mul, neg_div]
  linarith

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

abbrev matrix_level_data (g N M : ℕ) : Type :=
  paired_residue_indices (Fin g) M ⊕ paired_residue_indices (Fin g) M ⊕ (Option (Fin g) → paired_residue_indices (Fin g) N) × paired_residue_indices
    (Fin g) M

variable {g : ℕ}

noncomputable def PhasedCongruenceEquiv.phased_period_coordinate (γ : PhasedCongruenceEquiv (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (a : period_coordinate_space (Fin g)) (j : Option (Fin g)) : ℂ :=
  γ.phase a * period_coordinate_2 Ω (γ.map a) j

noncomputable def theta_coordinate_products (N M : ℕ) (a : period_coordinate_space (Fin g)) (χ : paired_residue_indices (Fin g) 2 →
    paired_residue_indices (Fin g) M)
    (ρ : period_coordinate_space (Fin g) → Option (Fin g) → ℂ) : matrix_level_data g N M → ℂ
  | .inl b => ρ (residue_period_coordinates b) none ^ matrix_dimension g
  | .inr (.inl b) =>
    (∏ c, ρ (residue_period_coordinates (χ c)) none) ^ 4 * ρ
      (residue_period_coordinates b) none ^ ((g + 2) * matrix_index_size g + 1)
  | .inr (.inr (I, b)) =>
    (M ^ g * (of fun i j => complex_phase (real_pairing (residue_period_coordinates (I i)) a) * ρ
      (a + residue_period_coordinates (I i)) j).det) ^ matrix_index_size g * ρ (residue_period_coordinates b) none

def relation_map_condition {M : ℕ} (χ : paired_residue_indices (Fin g) 2 → paired_residue_indices (Fin g) M) : Prop :=
  ∀ q : period_coordinate_space (Fin g), congruent_mod_valuation 4 q 0 → ∃ c, congruent_mod_valuation 2 (residue_period_coordinates (χ c)) q

end NumberFieldEmbeddings_1

end
