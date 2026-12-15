module

public import P.NormSqMulPowLeSumOfSquares_M02262
public import P.RestrictBlockCoordinates_M00904
public import P.ChainOfInjectiveReindexing_M07105

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1.DirectionalValuationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {𝒜 : PeriodDomainRepresentation} {D OrthogonalMatrixSplitting X Λ R : Type} [Fintype D] [Fintype OrthogonalMatrixSplitting] [Fintype X] [Fintype Λ] [Fintype R]
  {π : D → Equiv.Perm X} {cl : PrimitiveIdempotentData D OrthogonalMatrixSplitting → Bool → Fin 𝒜.z → Λ} {c c₁ N K B : ℕ}
  {n : PrimitiveIdempotentData D OrthogonalMatrixSplitting → X → (R → F) → ℕ} {V : (R → F) → (𝒜.RationalMatrixFamilyBounds → 𝒜.W) → DifferentialHeightData}

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (PairedRepresentationBounds D OrthogonalMatrixSplitting × X) × Fin z → Bool ⊕ Unit → R) (o : X) (ω : R → F) (g : PairedRepresentationBounds D OrthogonalMatrixSplitting)
def lie_100 (j : Fin z) : BoundedLieFiltration := fun b => ω (bit ((g, o), j) b)
def exists_bounded_conjugate_cocharacter : filtered_power_submodule :=
  (representation_indices (n · · ω) o g, fun row => o097893 (row_state_condition row (eval_eq_zero_of_aeval_eq_zero_of_indep (representation_indices (n · · ω) o g)) fun j => exists_bounded_projection_code (lie_100 bit o ω g j)))
def lattice_height_data_1 : ℕ := o097893 fun j : Fin z => j < eval_eq_zero_of_aeval_eq_zero_of_indep (representation_indices (n · · ω) o g) ∧ (exists_bounded_projection_code (lie_100 bit o ω g j)).isRight

variable {n} {Γ : BlockMatrixModel (Fin z) z}
lemma conjugate_cocharacter_bound (hn : ∀ k o, fin_orthonormal_basis Γ c (n k o)) :
    fin_orthonormal_basis Γ (card (PairedRepresentationBounds D OrthogonalMatrixSplitting) * (14 * c + 1400 + 2) + (14 * c + 1400)) (exists_bounded_conjugate_cocharacter n bit o) := by
  refine fin_orthonormal_basis.wei_100 fun g => ?_
  have len : fin_orthonormal_basis Γ _ fun ω => representation_indices (n · · ω) o g := (hn (paired_compatibility_data g) o).exi_114 (hn (map_bilinear_expression g) o)
  exact (len.exi_114 (fin_orthonormal_basis.wei_100 fun row => len.weighted_cardinality_bound (fun t : Fin z × Fin 8 => bit ((g, o), t.1))
    (fun t s b => t.1 < eval_eq_zero_of_aeval_eq_zero_of_indep s ∧ t.2 < binary_row_index row (exists_bounded_projection_code b)) (WeightedIrreducibilityBounds.fin.witt_filtration_finset_prod (WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations _)))).mono (by simp; omega)
end data

def representation_label_data (π : D → Equiv.Perm X) (cl : PrimitiveIdempotentData D OrthogonalMatrixSplitting → Bool → Fin 𝒜.z → Λ) (n : PrimitiveIdempotentData D OrthogonalMatrixSplitting → X → (R → F) → ℕ)
    (bit : (PairedRepresentationBounds D OrthogonalMatrixSplitting × X) × Fin 𝒜.z → Bool ⊕ Unit → R) (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → DifferentialHeightData)
    (ω : R → F) (a : X × ArithmeticCompatibility D OrthogonalMatrixSplitting → Λ → 𝒜.W) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (com_108 π cl (n · · ω) a) * ∏ g, ∏ o, conditional_height_data (𝓦 := 𝒜.period_domain_finite_data) ψ (eval_eq_zero_of_aeval_eq_zero_of_indep (representation_indices (n · · ω) o g))
    (curve_point_bound_of_auxiliary_bounds cl g (representation_indices (n · · ω) o g)) (fun j => exists_bounded_projection_code (lie_100 bit o ω g j))
    (∀ j : Fin 𝒜.z, filtered_action_condition (j < eval_eq_zero_of_aeval_eq_zero_of_indep (representation_indices (n · · ω) o g)) (lie_100 bit o ω g j)) fun v => a (paired_action π g v o)

abbrev extend_pair_index {U : Type} (scaled_pair_sum : R → Option (ℕ × Bool)) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim scaled_pair_sum fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma exists_dual_tangent_expansion {scaled_pair_sum : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → DifferentialHeightData} (ok : 𝒜.AffineRelationSystem)
    (hk : 𝒜.k < 𝒜.km) (hψ : ∀ x, IndicatorDecomposition 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : finite_matrix_family_condition 𝒜.P 𝒜.k 𝒜.f scaled_pair_sum V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × ArithmeticCompatibility D OrthogonalMatrixSplitting) * 𝒜.Γ.hom_100 c ≤ 𝒜.nb) (h3 : card ((PairedRepresentationBounds D OrthogonalMatrixSplitting × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : RationalBoxApproximation 𝒜 c N (Num_100 𝒜.σ₁ scaled_pair_sum) V fun ω (a : X × ArithmeticCompatibility D OrthogonalMatrixSplitting → Λ → 𝒜.W) => algebraic_independent_of_adjoin_eq_top (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (valuation_bound_polynomial_eval π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
        a (valuation_bound_polynomial_eval π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', finite_matrix_family_condition 𝒜.P (𝒜.k + 1) 𝒜.f (extend_pair_index (U := (PairedRepresentationBounds D OrthogonalMatrixSplitting × X) × Fin 𝒜.z) scaled_pair_sum (𝒜.P.i₀ + 𝒜.k)) V' ∧
      RationalBoxApproximation (𝒜.next 1) c N (Num_100 𝒜.σ₁ (extend_pair_index scaled_pair_sum (𝒜.P.i₀ + 𝒜.k))) V'
        (representation_label_data (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r)) (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hV, hS⟩ := RationalBoxApproximation.con_101 (U := (PairedRepresentationBounds D OrthogonalMatrixSplitting × X) × Fin 𝒜.z) (B := Unit) ok hk hR
    (fun κ a => com_108 π cl (n · · κ) a) _
    (fun κ a u => matrix_lattice_of_coprime_level (ψ · (differential_membership_iff π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < eval_eq_zero_of_aeval_eq_zero_of_indep (representation_indices (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => filtration_height_data (ψ · (differential_membership_iff π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < eval_eq_zero_of_aeval_eq_zero_of_indep (representation_indices (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => indicator_decomposition_of_action (ok.1 ▸ hψ _)) (fun κ a u => filtration_height_indicator) (fun κ a u b => filtration_height_eq_zero) h1 h2 h3
    (h.congr fun κ a => by rw [prod_indicator_eq_indicator_forall, indicator_mul_indicator]; exact (indicator_congr (paired_index_apply (hn · · κ) a)).symm)
  refine ⟨V', hV, hS.congr fun ω a => ?_⟩
  rw [representation_label_data, Fintype.prod_prod_type (α₁ := PairedRepresentationBounds D OrthogonalMatrixSplitting × X), Fintype.prod_prod_type (α₂ := X)]
  exact congrArg _ (prod_congr rfl fun g _ => prod_congr rfl fun o _ => (filtered_action_indicator_bound _).symm)

variable {bit : (PairedRepresentationBounds D OrthogonalMatrixSplitting × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

lemma paired_representation_bound_1 (A : finite_family_type 𝒜.W) (o : X) (hμ : fin_orthonormal_basis 𝒜.Γ c₁ (exists_bounded_conjugate_cocharacter n bit o)) (g : PairedRepresentationBounds D OrthogonalMatrixSplitting) (v : Fin 4) (j : Option (Fin 𝒜.z)) :
    fin_orthonormal_basis 𝒜.Γ (19 * c₁ + 6000) fun ω => differential_height_family (𝓦 := 𝒜.period_domain_finite_data) A (!opt (exists_bounded_conjugate_cocharacter n bit o ω)) (eval_eq_zero_of_aeval_eq_zero_of_indep (representation_indices (n · · ω) o g))
      (curve_point_bound_of_auxiliary_bounds cl g (representation_indices (n · · ω) o g)) (fun j => exists_bounded_projection_code (lie_100 bit o ω g j))
      (∀ j : Fin 𝒜.z, filtered_action_condition (j < eval_eq_zero_of_aeval_eq_zero_of_indep (representation_indices (n · · ω) o g)) (lie_100 bit o ω g j)) v j := by
  rcases j with _ | j
  · refine (((hμ.weighted_cardinality_bound (fun j => bit ((g, o), j)) (fun j s b => ¬ filtered_action_condition (j < eval_eq_zero_of_aeval_eq_zero_of_indep (s g).1) b) WeightedIrreducibilityBounds.fin).map
      fun m _ => algebraic_independent_of_adjoin_eq_top (m = 0)).mono (by simp; omega)).congr fun ω => ?_
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left, not_not]; rfl
  · have exists_finsupp_finite_place_exponents := fin_orthonormal_basis.wei_100 fun i : Fin 8 => hμ.weighted_cardinality_bound (fun t : Fin 𝒜.z × Fin 8 => bit ((g, o), t.1))
      (fun t s b => (t.1 < eval_eq_zero_of_aeval_eq_zero_of_indep (s g).1 ∧ t.2 < binary_row_index (!opt s) (exists_bounded_projection_code b)) ∧
        Fintype.equivFin _ t < Fintype.equivFin _ (j, i)) (WeightedIrreducibilityBounds.fin.witt_filtration_finset_prod (WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations _))
    refine ((((hμ.exi_114 (fin_orthonormal_basis.restrict_block_coordinates (bit ((g, o), j)))).exi_114 exists_finsupp_finite_place_exponents).map fun s => row_height_data (𝓦 := 𝒜.period_domain_finite_data) A (!opt s.1.1)
      (eval_eq_zero_of_aeval_eq_zero_of_indep (s.1.1 g).1) (curve_point_bound_of_auxiliary_bounds cl g (s.1.1 g).1) v j (exists_bounded_projection_code s.1.2) s.2).mono (by simp; omega)).congr fun ω => ?_
    simp only [differential_height_family, Option.elim, exi_111, ← prime_index_count_eq_card]; rfl

lemma product_expansion_of_local_factors {A : finite_family_type 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → DifferentialHeightData} (hA : ∀ row s side, 𝒜.EtaleSolution _ (A row s side))
    (hψ : ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (block_corner_index row side p.1) p.2) θ))
    (hμ : ∀ o, fin_orthonormal_basis 𝒜.Γ c₁ (exists_bounded_conjugate_cocharacter n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : RationalBoxApproximation 𝒜 c N G V (representation_label_data π cl n bit ψ)) :
    RationalBoxApproximation 𝒜 (c + card (PairedRepresentationBounds D OrthogonalMatrixSplitting × Fin 4) + (19 * c₁ + 6000) + 3 + 2) (N + (13 * B + 4 * card (PairedRepresentationBounds D OrthogonalMatrixSplitting) * card X)) G V
      fun ω a => algebraic_independent_of_adjoin_eq_top (paired_representation_condition π cl (n · · ω) (exists_bounded_conjugate_cocharacter n bit · ω) (fun o => opt (exists_bounded_conjugate_cocharacter n bit o ω)) a) := by
  refine (RationalBoxApproximation.finite_projection_reduction (ProjectiveBoxChart := fun ω a => algebraic_independent_of_adjoin_eq_top (com_108 π cl (n · · ω) a)) ((WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations Bool).witt_filtration_finset_prod WeightedIrreducibilityBounds.fin) ?_ (paired_action π) (representation_index_injective π)
    (fun g o v u => ?_) (fun g o => paired_representation_bound_1 A o (hμ o) g)
    (fun g o ω => permuted_relation_count_bound (𝓦 := 𝒜.period_domain_finite_data) (hA _) (hψ _) ?_ _ _ _) (fun ω hω => ?_) h).congr fun ω a => (indicator_mul_indicator ..).symm
  · have := 𝒜.hz.out; simp [WeightedIrreducibilityBounds]; nlinarith [sq_nonneg 𝒜.z]
  · exact ((hμ o).map fun s => in_row_window (eval_eq_zero_of_aeval_eq_zero_of_indep (s g).1) ((s g).2 !opt s) v u).mono (by omega)
  · have := representation_index_size_bounds (n := (n · · ω)) o g; have := hn (paired_compatibility_data g) o ω; omega
  · have h1 : ∑ g, ∑ o, n (paired_compatibility_data g) o ω ≤ B := le_trans (by rw [sum_eq_sum_paired_components]; omega) (hB ω hω)
    have h2 : ∑ g, ∑ o, eval_eq_zero_of_aeval_eq_zero_of_indep (representation_indices (n · · ω) o g) * 4 ≤ ∑ g, ∑ o, n (paired_compatibility_data g) o ω :=
      sum_le_sum fun g _ => sum_le_sum fun o _ => (representation_index_size_bounds (n := (n · · ω)) o g).1
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, smul_eq_mul] at h2 ⊢
    nlinarith

lemma paired_orthonormal_basis {μ : X → (R → F) → PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule} {op : X → (R → F) → Bool} (hn : ∀ k o, fin_orthonormal_basis 𝒜.Γ c₁ (n k o))
    (hμ : ∀ o, fin_orthonormal_basis 𝒜.Γ c₁ (μ o)) (ho : ∀ o, fin_orthonormal_basis 𝒜.Γ c₁ (op o)) (q p o) :
    fin_orthonormal_basis 𝒜.Γ (card (finite_pair_index_1 D OrthogonalMatrixSplitting) * (c₁ + 2) + 3 * c₁ + 4) fun ω => norm_sq_mul_pow_le_sum_of_squares π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · exact (((fin_orthonormal_basis.wei_100 fun k : finite_pair_index_1 D OrthogonalMatrixSplitting => hn k o).exi_114 ((ho o).exi_114 (ho (π k.1.1 o)))).mono (by omega)).map
      fun s => chain_matrix_data cl s.1 s.2.1 s.2.2 k p
  · exact (((hμ o).exi_114 (ho o)).mono (by omega)).map fun s => normalized_chain_inverse cl s.1 s.2 g p

lemma rational_box_approximation_of_orthonormal {μ : X → (R → F) → PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule} {op : X → (R → F) → Bool} (ho : ∀ o, fin_orthonormal_basis 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = representation_indices (n · · ω) o g)
    (h : RationalBoxApproximation 𝒜 c N G V fun ω a => algebraic_independent_of_adjoin_eq_top (paired_representation_condition π cl (n · · ω) (μ · ω) (op · ω) a)) :
    RationalBoxApproximation 𝒜 (card (ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting) + c + 2 * c₁ + 414) N G V fun ω (a : X → ChainMatrixConditions D OrthogonalMatrixSplitting Λ 𝒜.z → 𝒜.W) =>
      algebraic_independent_of_adjoin_eq_top (∀ q o p (j : Fin 𝒜.z), j < (norm_sq_mul_pow_le_sum_of_squares π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (abs_sum_le_of_forall_le π q (norm_sq_mul_pow_le_sum_of_squares π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((norm_sq_mul_pow_le_sum_of_squares π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (abs_sum_le_of_forall_le π q (norm_sq_mul_pow_le_sum_of_squares π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((norm_sq_mul_pow_le_sum_of_squares π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) :=
  (h.exists_alg_closed_valuation_extension (fun ω x => paired_branch_step π (op x.1 ω) x) (fun y => ((exists_product_coeff_of_bounded_degree π y.2.2)⁻¹ y.1, y.2.1)) (fun _ _ => by simp [paired_branch_step])
    fun y => (ho ((exists_product_coeff_of_bounded_degree π y.2.2)⁻¹ y.1)).map fun s => paired_branch_step π s ((exists_product_coeff_of_bounded_degree π y.2.2)⁻¹ y.1, y.2.1) = y).congr
    fun ω a => indicator_congr (chain_entry_comparison (hμ · ω) a)

section good
variable {U : Type} [Fintype U] {scaled_pair_sum : R → Option (ℕ × Bool)} {i σ : ℕ} {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma prime_power_window_restrict_left_1 (h : Num_100 σ (extend_pair_index scaled_pair_sum i) ω) : Num_100 σ scaled_pair_sum fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)
lemma count_active_bits_le (h : Num_100 σ (extend_pair_index scaled_pair_sum i) ω) (b : Bool) : o097893 (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, b))
end good

lemma sum_lattice_height_sq_le {σ : ℕ} {ω : R → F} (h : ∀ b, o097893 (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, lattice_height_data_1 n bit o ω g ^ 2 ≤ 2 * (𝒜.z * σ) := by
  have one : ∀ o g, lattice_height_data_1 n bit o ω g ≤ ∑ b, o097893 fun j => ω (bit ((g, o), j) (.inl b)) = 1 := fun o g => by
    simp only [lattice_height_data_1, count_eq_sum_indicator, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h0 h1 h2 <;> first | omega | exact absurd (unit_coord_of_is_right h0.2) (by simp [lie_100, *])
  have all : ∑ o, ∑ g, lattice_height_data_1 n bit o ω g ≤ 2 * σ := calc
    _ ≤ ∑ b, o097893 fun u => ω (bit u (.inl b)) = 1 := by
      simp only [count_prod_eq_sum (α := PairedRepresentationBounds D OrthogonalMatrixSplitting × X), Fintype.sum_prod_type (α₂ := X)]
      rw [sum_comm, sum_comm (γ := Bool)]
      exact sum_le_sum fun g _ => by rw [sum_comm]; exact sum_le_sum fun o _ => one o g
    _ ≤ 2 * σ := by simpa [two_mul] using add_le_add (h true) (h false)
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * lattice_height_data_1 n bit o ω g := sum_le_sum fun o _ => sum_le_sum fun g _ => by
        rw [sq]; exact Nat.mul_le_mul_right _ ((bounded_lift_relation_mono fun _ _ => trivial).trans (by simp))
    _ ≤ _ := by simp only [← mul_sum]; nlinarith

lemma paired_sum_squares_bound {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, o097893 (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((norm_sq_mul_pow_le_sum_of_squares π cl (n · · ω) (exists_bounded_conjugate_cocharacter n bit · ω) (fun o => opt (exists_bounded_conjugate_cocharacter n bit o ω)) q p o).coordinate_weight : ℝ)) ^ 2 / encard_ge_of_short_vector q ≤
      (1 + δ) * (Ψ / 640 + card (PairedRepresentationBounds D OrthogonalMatrixSplitting) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have node : ∀ o, ∑ q, (∑ p, ((norm_sq_mul_pow_le_sum_of_squares π cl (n · · ω) (exists_bounded_conjugate_cocharacter n bit · ω) (fun o => opt (exists_bounded_conjugate_cocharacter n bit o ω)) q p o).coordinate_weight : ℝ)) ^ 2 /
      encard_ge_of_short_vector q ≤ (1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (PairedRepresentationBounds D OrthogonalMatrixSplitting)) +
        (1 + δ⁻¹) * ∑ g, (lattice_height_data_1 n bit o ω g : ℝ) ^ 2 := fun o => by
    have h1 := paired_coordinate_estimate hδ (exists_bounded_conjugate_cocharacter n bit o ω) (lattice_height_data_1 n bit o ω) fun g =>
      card_permuted_relations (c := eval_eq_zero_of_aeval_eq_zero_of_indep (representation_indices (n · · ω) o g))
        (by have := representation_index_size_bounds (n := (n · · ω)) o g; have := hn (paired_compatibility_data g) o; omega) _
    have h2 : 0 ≤ δ * ∑ k : finite_pair_index_1 D OrthogonalMatrixSplitting, (n k o ω : ℝ) ^ 2 := by positivity
    rw [sum_sq_coordinate_weights, sum_eq_sum_paired_components]
    simp only [exists_bounded_conjugate_cocharacter, representation_indices] at h1 ⊢
    linarith
  have integral_coordinate_specialization : ∑ o, ∑ g, (lattice_height_data_1 n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast sum_lattice_height_sq_le h
  rw [sum_comm] at hΨ ⊢
  refine (sum_le_sum fun o _ => node o).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_comm (card X : ℝ)]
  gcongr

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1.DirectionalValuationData
