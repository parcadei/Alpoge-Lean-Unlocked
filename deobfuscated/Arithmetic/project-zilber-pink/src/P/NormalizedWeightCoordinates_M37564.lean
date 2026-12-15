import P.ContDiffAtSmulFderivApply_M69297

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_measure_bound_condition_1
open finite_scale_index finite_scale_index.BinaryPolynomial_1 finite_scale_index.BinaryPolynomial_1.W Matrix Module finite_scale_index.L
open finite_scale_index.Lie (Sub exists_integral_commutator_expansion)

variable {n c₀ : ℕ} {L : IntegralLieBracket n} {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {O : ValuationSubring K} {β c y : K} {U : WeightedIrreducibilityBounds n K}
def idempotent_off_diagonal_block_condition (d : Loc L ι c₀ O β U) : Prop := ∀ c (h : c ≠ 0) (E : Matrix ι ι K), complex_matrix_condition_9 O E → E * E = E → ∀ g : ι → d.Γ,
  (∀ γ : d.Γ, ∃ j, (1 - E) * ((g j)⁻¹ * γ).1.2.1 * E ∈ cont_diff_at_smul_fderiv_apply O h ∧ (1 - E) * (γ⁻¹ * g j).1.2.1 * E ∈ cont_diff_at_smul_fderiv_apply O h) →
    ∀ x ∈ U, complex_matrix_condition_9 O (d.ρ x) → (1 - E) * β • d.ρ x * E ∈ cont_diff_at_smul_fderiv_apply O h
theorem idempotent_off_diagonal_block_condition.up {d : Loc L ι c₀ O β U} (s : idempotent_off_diagonal_block_condition d) (m : c ∈ O) : idempotent_off_diagonal_block_condition (up d m) := fun t h E i e g a x p q => by
  rw [mul_smul, mul_smul_comm, smul_mul_assoc]
  exact Submodule.smul_mem _ (⟨c, m⟩ : O) (s t h E i e g a x p q)
section
variable (O U) (V : WeightedIrreducibilityBounds n K) (ρ : complex_coordinate_condition n K →ₗ[K] Matrix ι ι K)
def BoundedCentralizerWitness (g : transform_compatible n K) (h : Matrix ι ι K) : Prop := complex_matrix_condition_9 O g ∧ complex_matrix_condition_9 O h ∧ ∀ x ∈ U, g *ᵥ x ∈ U ∧ (x ∈ V → g *ᵥ x ∈ V) ∧
  h * ρ x = ρ (g *ᵥ x) * h
def NormalizedWeightCoordinates (h h' : Matrix ι ι K) : Prop := h * h' = 1 ∧ ∃ g g', g * g' = 1 ∧ BoundedCentralizerWitness O U V ρ g h ∧ BoundedCentralizerWitness O U V ρ g' h'
def iterated_ratio_closure (c : K) (A : Matrix ι ι K) : Prop := ∀ i j, O.valuation (A i j) < O.valuation c
def valuation_root_condition_1 (β : K) : Prop := ∀ c ≠ 0, ∀ E : Matrix ι ι K, complex_matrix_condition_9 O E → E * E = E → ∀ s s' : ι → Matrix ι ι K,
  (∀ j, NormalizedWeightCoordinates O U V ρ (s j) (s' j)) → (∀ h h', NormalizedWeightCoordinates O U V ρ h h' → ∃ j, iterated_ratio_closure O c ((1 - E) * (s' j * h) * E) ∧
    iterated_ratio_closure O c ((1 - E) * (h' * s j) * E)) → ∀ x ∈ U, complex_matrix_condition_9 O (ρ x) → iterated_ratio_closure O c ((1 - E) * β • ρ x * E)
variable {O U V ρ}
theorem BoundedCentralizerWitness.mul {g g' h h'} (p : BoundedCentralizerWitness O U V ρ g h) (q : BoundedCentralizerWitness O U V ρ g' h') : BoundedCentralizerWitness O U V ρ (g * g') (h * h') :=
  ⟨O.toSubring.matrix.mul_mem p.1 q.1, O.toSubring.matrix.mul_mem p.2.1 q.2.1, fun x m => by
    obtain ⟨a, b, e⟩ := q.2.2 x m
    obtain ⟨a', b', e'⟩ := p.2.2 _ a
    rw [← mulVec_mulVec]
    exact ⟨a', b' ∘ b, by rw [mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩⟩
theorem BoundedCentralizerWitness.tendsto_of_flat_valuation_transfer : BoundedCentralizerWitness O U V ρ 1 1 := ⟨one_mem O.toSubring.matrix, one_mem O.toSubring.matrix, fun x m => by simp [m]⟩
end
def homogeneous_relation_matrix (d : Loc L ι c₀ O β U) : Loc L ι c₀ O β U :=
  { d with
    Γ := { carrier := {γ | BoundedCentralizerWitness O U (d.𝔰 ⊔ d.𝔢) d.ρ γ.1.1 γ.2.1 ∧ BoundedCentralizerWitness O U (d.𝔰 ⊔ d.𝔢) d.ρ γ⁻¹.1.1 γ⁻¹.2.1}
           mul_mem' := fun p q => ⟨p.1.mul q.1, q.2.mul p.2⟩
           one_mem' := ⟨BoundedCentralizerWitness.tendsto_of_flat_valuation_transfer, BoundedCentralizerWitness.tendsto_of_flat_valuation_transfer⟩
           inv_mem' := fun p => ⟨p.2, p.1⟩ }
    grp := fun _ h => h.1 }
theorem finite_index_homogeneous_relation {d : Loc L ι c₀ O β U} (s : d.finite_index_span_condition) : (homogeneous_relation_matrix d).finite_index_span_condition := fun Γ _ a b ⟨π, h_loc_21154, e⟩ x p q =>
  have l : d.Γ ≤ (homogeneous_relation_matrix d).Γ := fun γ m => ⟨d.grp γ m, d.grp _ (inv_mem m)⟩
  Submodule.span_mono (Set.image_mono inf_le_left) (s (Γ ⊓ d.Γ) inf_le_right
    ((Subgroup.inf_relIndex_right _ _).trans_ne fun z => a (Subgroup.relIndex_eq_zero_of_le_right l z))
    ((Subgroup.inf_relIndex_right _ _).trans_le ((Subgroup.relIndex_le_of_le_right l a).trans b))
    ⟨π, h_loc_21154, fun γ m u => ⟨e γ (l m) u, m⟩⟩ x p q)
theorem exists_graded_valuation_bounds (d : Loc L ι c₀ O β U) : idempotent_off_diagonal_block_condition (homogeneous_relation_matrix d) ↔ valuation_root_condition_1 O U (d.𝔰 ⊔ d.𝔢) d.ρ β := by
  have k : ∀ γ : (homogeneous_relation_matrix d).Γ, NormalizedWeightCoordinates O U (d.𝔰 ⊔ d.𝔢) d.ρ γ.1.2.1 γ⁻¹.1.2.1 := fun γ => ⟨γ.1.2.mul_inv, _, _, γ.1.1.mul_inv, γ.2⟩
  have k' : ∀ h h', NormalizedWeightCoordinates O U (d.𝔰 ⊔ d.𝔢) d.ρ h h' → ∃ γ : (homogeneous_relation_matrix d).Γ, γ.1.2.1 = h ∧ γ⁻¹.1.2.1 = h' := fun h h' ⟨e, g, g', e', p⟩ =>
    ⟨⟨(⟨g, g', e', mul_eq_one_comm.1 e'⟩, ⟨h, h', e, mul_eq_one_comm.1 e⟩), p⟩, rfl, rfl⟩
  refine ⟨fun s c h E i e u u' p a => ?_, fun s c h E i e g a => s c h E i e _ _ (fun j => k (g j)) fun u u' p => ?_⟩
  · choose g g1 g2 using fun j => k' _ _ (p j)
    obtain rfl := funext g1
    obtain rfl := funext g2
    exact s c h E i e g fun γ => a _ _ (k γ)
  · obtain ⟨γ, rfl, rfl⟩ := k' _ _ p
    exact a γ
def exists_bounded_integer_kernel_generators (A : transform_compatible n K) : WeightedIrreducibilityBounds n K := LinearMap.ker A.mulVecLin
theorem matrix_projection_surjective : Function.Surjective (exists_bounded_integer_kernel_generators : transform_compatible n K → _) := fun V => by
  obtain ⟨f, h⟩ := LinearMap.exists_extend (LinearMap.id (R := K) (M := V))
  refine ⟨LinearMap.toMatrix' (LinearMap.id - V.subtype ∘ₗ f), Submodule.ext fun x => ?_⟩
  rw [exists_bounded_integer_kernel_generators, LinearMap.mem_ker, mulVecLin_apply, LinearMap.toMatrix'_mulVec]
  exact sub_eq_zero.trans ⟨fun e => Set.mem_of_eq_of_mem e (f x).2, fun m => (congrArg Subtype.val (LinearMap.congr_fun h ⟨x, m⟩)).symm⟩
variable (L c₀ O β y U) in
def SubspaceDivisorData (Z 𝔢 𝔰 𝔱 : WeightedIrreducibilityBounds n K) (e : Fin n → transform_compatible n K) (ρ : complex_coordinate_condition n K →ₗ[K] Matrix ι ι K) (f : Fin n → complex_coordinate_condition n K) : Prop :=
  (level_lattice_pair L 𝔢 ∧ level_lattice_pair L U ∧ level_lattice_pair L 𝔰 ∧ ∀ x ∈ 𝔰, x ∈ 𝔢 ⊔ U) ∧ ((∀ a ∈ Z, com_120 L a (Z ⊔ 𝔢 ⊔ U)) ∧ ∀ a ∈ 𝔢, com_120 L a U) ∧
  ((∀ i, f i ∈ Z ∧ ∀ χ, ∃ m : Finset.Icc (-c₀ : ℤ) c₀, ad L K (f i) * e χ = (m.1 : K) • e χ) ∧
    ∀ x ∈ Z, ∃ a : Fin n → K, ∑ i, a i • f i = x) ∧ (∀ a, com_120 L a (Z ⊔ 𝔢 ⊔ 𝔰) → com_120 L a U) ∧
  (((∀ χ, e χ * e χ = e χ) ∧ (∀ χ ψ, χ ≠ ψ → e χ * e ψ = 0) ∧ ∑ χ, e χ = 1) ∧ (∀ χ, complex_matrix_condition_9 O (β • e χ)) ∧ (∀ x ∈ 𝔱, x ∈ 𝔰) ∧
    (∀ x ∈ 𝔰, com_120 L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ Z, ∃ a : Fin n → K, ∑ i, a i • e i = ad L K s) ∧ (β ∈ O ∧ EquivariantThetaMap L O β 𝔢) ∧
  ((∀ x ∈ U, ∀ z ∈ U, ρ x = ρ z → x = z) ∧ ∀ x ∈ U, (∀ x' ∈ U, ρ (exists_integral_commutator_expansion L K x x') = ρ x * ρ x' - ρ x' * ρ x) ∧
    (GeneratedFunctionAlgebra O x → complex_matrix_condition_9 O (β • ρ x)) ∧ ((∀ a ∈ U, complex_matrix_condition_9 O (ρ a) → (ρ x * ρ a).trace ∈ O) → complex_matrix_condition_9 O (β • ρ x))) ∧
  valuation_root_condition_1 O U (𝔰 ⊔ 𝔢) ρ β ∧ ∃ x ∈ U, (∀ a ∈ U, GeneratedFunctionAlgebra O a → x ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ a ∈ O) ∧ ∃ i, y = x i
variable (L ι c₀ O) in
def subspace_weight (p : K × K) : Prop := ∃ (u z e s t : transform_compatible n K) (ε : Fin n → transform_compatible n K) (r : Fin n → Matrix ι ι K) (f : Fin n → complex_coordinate_condition n K),
  SubspaceDivisorData c₀ L O p.1 p.2 (exists_bounded_integer_kernel_generators u) (exists_bounded_integer_kernel_generators z) (exists_bounded_integer_kernel_generators e) (exists_bounded_integer_kernel_generators s) (exists_bounded_integer_kernel_generators t) ε (Fintype.linearCombination K r) f
variable (L ι c₀ O) in
def projective_residue_value (p : K × K) : Prop := ∃ (U : WeightedIrreducibilityBounds n K) (d : Loc L ι c₀ O p.1 U), idempotent_off_diagonal_block_condition (homogeneous_relation_matrix d) ∧
  ∃ x ∈ U, (∀ a ∈ U, GeneratedFunctionAlgebra O a → x ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ a ∈ O) ∧ ∃ i, p.2 = x i
open Polynomial in
theorem measure_estimate_of_continuous_graph {A E : transform_compatible n K} {t : K} (h : A * E = t • E) (p : ℤ[X]) : aeval A p * E = aeval t p • E := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, ← Algebra.smul_def, algebraMap_smul]
  | add p q a b => rw [map_add, map_add, add_mul, add_smul, a, b]
  | monomial k a b => rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, aeval_X, aeval_X, mul_assoc, h, mul_smul_comm, b,
      smul_smul, mul_comm]
theorem subspace_weight_iff_projective_residue [CharZero K] {p : K × K} : subspace_weight c₀ L ι O p ↔ projective_residue_value c₀ L ι O p := by
  have pr : ∀ t : K, Polynomial.aeval t (∏ i ∈ Finset.Icc (-c₀ : ℤ) c₀, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0 ↔
      ∃ m : Finset.Icc (-c₀ : ℤ) c₀, t = m.1 := fun t => by simp [Finset.prod_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro ⟨u, z, e, s, t, ε, r, f, a1, a2, ⟨a3, h_le_5401⟩, le_one_sub_inv_mul, ⟨iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7, iterate_ack_six_le_ack_eight, hierarchy_le_of_domain_vector⟩, evr_100, blm_100, def_100, par_102⟩
    refine ⟨_, ⟨exists_bounded_integer_kernel_generators z, exists_bounded_integer_kernel_generators e, exists_bounded_integer_kernel_generators s, ε, _, ⊥, ⟨⟨spectral_condition_of_level_lattice a1.1, spectral_condition_of_level_lattice a1.2.1, spectral_condition_of_level_lattice a1.2.2.1, a1.2.2.2⟩, a2, fun x m => ?_, le_one_sub_inv_mul⟩,
      ⟨⟨⟨iterate_two_pow_le_ack.1, iterate_two_pow_le_ack.2.1⟩, iterate_two_pow_le_ack.2.2⟩, iterate_ack_le_higher_ack, _, a7, iterate_ack_six_le_ack_eight, fun x m => (Submodule.mem_span_range_iff_exists_fun K).2 (hierarchy_le_of_domain_vector x m)⟩, evr_100, blm_100,
      fun γ m => Subgroup.mem_bot.1 m ▸ BoundedCentralizerWitness.tendsto_of_flat_valuation_transfer⟩, (exists_graded_valuation_bounds _).2 def_100, par_102⟩
    obtain ⟨a, rfl⟩ := h_le_5401 x m
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a3 i).1, (mul_one _).symm.trans ?_⟩)
    rw [← iterate_two_pow_le_ack.2.2, Finset.mul_sum]
    exact Finset.sum_eq_zero fun χ _ => ((a3 i).2 χ).elim fun m h => by rw [measure_estimate_of_continuous_graph h, (pr _).2 ⟨m, rfl⟩, zero_smul]
  · rintro ⟨U, d, def_100, par_102⟩
    rw [exists_graded_valuation_bounds] at def_100
    obtain ⟨Z, E, S, ε, ρ, Γ, ⟨a1, a2, a3, le_one_sub_inv_mul⟩, ⟨iterate_two_pow_le_ack, iterate_ack_le_higher_ack, T, a7, iterate_ack_six_le_ack_eight, hierarchy_le_of_domain_vector⟩, evr_100, blm_100, exi_122⟩ := d
    obtain ⟨f, f1, f2⟩ := exists_spanning_family_in_set (S := {z ∈ Z | IntegralMatrixRealization c₀ (ad L K z)}) ⟨zero_mem _, by
      rw [IntegralMatrixRealization, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul]; simp [ad_zero_2]⟩
    obtain ⟨r, rfl⟩ : ∃ r, Fintype.linearCombination K r = ρ := ⟨fun i => ρ (Pi.single i 1), LinearMap.ext fun x => by
      simp only [Fintype.linearCombination_apply, ← map_smul, ← map_sum, ← pi_eq_sum_univ']⟩
    obtain ⟨u, rfl⟩ := matrix_projection_surjective U
    obtain ⟨z, rfl⟩ := matrix_projection_surjective Z
    obtain ⟨e, rfl⟩ := matrix_projection_surjective E
    obtain ⟨s, rfl⟩ := matrix_projection_surjective S
    obtain ⟨t, rfl⟩ := matrix_projection_surjective T
    have h_loc_15698 := fun x m => (Submodule.mem_span_range_iff_exists_fun K).1 (hierarchy_le_of_domain_vector x m)
    refine ⟨u, z, e, s, t, ε, r, f, ⟨level_lattice_pair_of_spectral_condition a1.1, level_lattice_pair_of_spectral_condition a1.2.1, level_lattice_pair_of_spectral_condition a1.2.2.1, a1.2.2.2⟩, a2, ⟨fun i => ⟨(f1 i).1, fun χ => ?_⟩,
      fun x m => f2 x (a3 m)⟩, le_one_sub_inv_mul, ⟨⟨iterate_two_pow_le_ack.idem, iterate_two_pow_le_ack.ortho, iterate_two_pow_le_ack.complete⟩, iterate_ack_le_higher_ack, a7, iterate_ack_six_le_ack_eight, h_loc_15698⟩, evr_100, blm_100, def_100, par_102⟩
    obtain ⟨a, h⟩ := h_loc_15698 _ (Submodule.mem_sup_right (f1 i).1)
    have k : ad L K (f i) * ε χ = a χ • ε χ := by
      rw [← h, Finset.sum_mul, Finset.sum_eq_single χ (fun ψ _ o => by rw [smul_mul_assoc, iterate_two_pow_le_ack.ortho o, smul_zero]) (by simp),
        smul_mul_assoc, (iterate_two_pow_le_ack.idem χ).eq]
    obtain o | o := smul_eq_zero.1 ((measure_estimate_of_continuous_graph k _).symm.trans ((congrArg (· * ε χ) (f1 i).2).trans (zero_mul _)))
    · obtain ⟨m, o⟩ := (pr _).1 o
      exact ⟨m, by rw [k, o]⟩
    · exact ⟨⟨0, by simp⟩, by rw [o, mul_zero, smul_zero]⟩
theorem projective_residue_value.exists_adjoin_coeffs_of_valuation_cover {u u' : K} (a : u ∈ O) (b : u' ∈ O) : projective_residue_value c₀ L ι O (β, y) → projective_residue_value c₀ L ι O (u * β, u' * y) :=
  fun ⟨U, d, s, x, m, h, i, e⟩ => ⟨U, up d a, s.up a, u' • x, U.smul_mem _ m, fun z p q => smul_dotProduct u' x _ ▸ mul_mem b (h z p q),
    i, congrArg (u' * ·) e⟩

end PolynomialMethods.prime_measure_bound_condition_1
