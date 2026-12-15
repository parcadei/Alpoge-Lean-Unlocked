import P.ExistsSimpleLieAlgebraRealization_M66587
import P.ExistsBaseCoordinatesOfGaloisStableLin_M81385
import P.TangentMinorCrossIdentity_M02029

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension
open Matrix LieAlgebra LieModule LieSubalgebra finite_scale_index.LT finite_scale_index.LT.A finite_scale_index.Lie finite_scale_index.L Complex
open Module (finrank finBasis)
open Top (BoundedLieFiltration)
variable {n r : ℕ} {L : IntegralLieBracket n} {J : complex_coordinate_condition n ℝ} {E : BoundedLieFiltration} {A : Matrix (Fin r) (Fin r) ℤ} {U : RootCorootAxioms n} {V : Submodule ℂ (complex_coordinate_condition n ℂ)}
  {s : Set (complex_coordinate_condition n ℂ)} {t x y : complex_coordinate_condition n ℂ} {v : Fin r → ℤ} {σ : InvariantTensorStabilizer}

def aeval_eq_zero_iff_of_prime_relation (V : Submodule ℂ (complex_coordinate_condition n ℂ)) : RootCorootAxioms n := (V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)
def matrix_transform_compatible (V : Submodule ℂ (complex_coordinate_condition n ℂ)) : Prop := ∀ σ, ∀ v ∈ V, S σ v ∈ V
theorem linear_map_mem_of_span : exists_uniform_bound_of_small_sq_integral U ≤ V ↔ ∀ u ∈ U, LT.A.intermediate_field_of_polynomial_hypotheses u ∈ V := Submodule.span_le.trans Set.image_subset_iff
theorem mem_image_subspace_iff {u} : LT.A.intermediate_field_of_polynomial_hypotheses u ∈ exists_uniform_bound_of_small_sq_integral U ↔ u ∈ U := (root_coordinate_mem (y := cartier_operator_of_perfect_field u)).trans mem_residue_set_iff
theorem commutator_mem_scalar_extension {U' : RootCorootAxioms n} (h : ∀ u ∈ U, ∀ w ∈ U', B L (LT.A.intermediate_field_of_polynomial_hypotheses u) (LT.A.intermediate_field_of_polynomial_hypotheses w) ∈ V) (a : x ∈ exists_uniform_bound_of_small_sq_integral U) (b : y ∈ exists_uniform_bound_of_small_sq_integral U') : B L x y ∈ V :=
  mem_bilinear_preimage_iff.1 (linear_map_mem_of_span.2 (fun u c => mem_bilinear_preimage_iff.2 fun _ d => linear_map_mem_of_span (V := V.comap (B L (LT.A.intermediate_field_of_polynomial_hypotheses u))).2 (h u c) d) a) y b
theorem recover_compatible_subspace (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (h : matrix_transform_compatible V) : exists_uniform_bound_of_small_sq_integral (aeval_eq_zero_iff_of_prime_relation V) = V := by
  classical
  refine le_antisymm (linear_map_mem_of_span.2 fun _ m => m) fun v m => ?_
  suffices k : ∀ s : Finset (Fin n), ∀ v ∈ V, (∀ i ∉ s, v i = 0) → v ∈ exists_uniform_bound_of_small_sq_integral (aeval_eq_zero_iff_of_prime_relation V) from k Finset.univ v m (by simp)
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro v m z
    have e : ∀ k ∈ s, ∀ w ∈ V, (∀ i ∉ s, w i = 0) → w k = 0 → w ∈ exists_uniform_bound_of_small_sq_integral (aeval_eq_zero_iff_of_prime_relation V) := fun k a w b c d =>
      ih _ (Finset.erase_ssubset a) w b fun i t => (eq_or_ne i k).elim (· ▸ d) fun q => c i fun u => t (Finset.mem_erase.2 ⟨q, u⟩)
    obtain rfl | v0 := eq_or_ne v 0
    · exact zero_mem _
    obtain ⟨w, wei_121, tez_100, twm_100, analytic_tensor_entry⟩ : ∃ w, w ≠ 0 ∧ w ∈ V ∧ (∀ i ∉ s, w i = 0) ∧ w ∈ exists_uniform_bound_of_small_sq_integral (aeval_eq_zero_iff_of_prime_relation V) := by
      by_contra! c
      obtain ⟨k, a : v k ≠ 0⟩ := Function.ne_iff.1 v0
      have u1 := V.smul_mem (v k)⁻¹ m
      have mem_subfield_of_algebraic_sequence : ∀ i ∉ s, ((v k)⁻¹ • v) i = 0 := fun i t => by simp [z i t]
      have triple_sub_one_mul_eq_zero : ((v k)⁻¹ • v) k = 1 := inv_mul_cancel₀ a
      generalize (v k)⁻¹ • v = u at u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero
      have u4 : ∀ σ : InvariantTensorStabilizer, ∀ i ∉ s, (S σ u - u) i = 0 := fun σ i t => show σ (u i) - u i = 0 by simp [mem_subfield_of_algebraic_sequence i t]
      choose q hq using fun i => fixed_of_rational_approximation a2 (c := u i) fun σ => congrFun (sub_eq_zero.1 (by_contra fun d =>
        c (S σ u - u) d (sub_mem (h σ u u1) u1) (u4 σ) (e k (by_contra fun t => a (z k t)) _ (sub_mem (h σ u u1) u1) (u4 σ)
          (show σ (u k) - u k = 0 by simp [triple_sub_one_mul_eq_zero])))) i
      obtain rfl : LT.A.intermediate_field_of_polynomial_hypotheses q = u := funext hq
      exact c _ (fun d => by simp [d] at triple_sub_one_mul_eq_zero) u1 mem_subfield_of_algebraic_sequence (mem_image_subspace_iff.2 u1)
    obtain ⟨k, a : w k ≠ 0⟩ := Function.ne_iff.1 wei_121
    simpa using add_mem (e k (by_contra fun t => a (twm_100 k t)) _ (sub_mem m (V.smul_mem (v k / w k) tez_100))
      (fun i t => by simp [z i t, twm_100 i t]) (by simp [a])) (Submodule.smul_mem _ (v k / w k) analytic_tensor_entry)
theorem finrank_complexification : finrank ℂ (exists_uniform_bound_of_small_sq_integral U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have e : exists_uniform_bound_of_small_sq_integral U = Submodule.span ℂ (Set.range fun k => LT.A.intermediate_field_of_polynomial_hypotheses (b k)) := le_antisymm (linear_map_mem_of_span.2 fun x h =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun k => b.repr ⟨x, h⟩ k, funext fun i => by
      simpa [LT.A.intermediate_field_of_polynomial_hypotheses, -Module.Basis.sum_repr] using congrArg (fun z : U => (z.1 i : ℂ)) (b.sum_repr ⟨x, h⟩)⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => mem_image_subspace_iff.2 (b k).2))
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  exact ((linearIndependent_algebraMap_comp_iff (S := ℂ)).2 (b.linearIndependent.map' U.subtype U.ker_subtype) :)
def permuted_coordinate_valuation_gap (s : Set (complex_coordinate_condition n ℂ)) : Submodule ℂ (complex_coordinate_condition n ℂ) := Submodule.span ℂ {y | ∃ σ, ∃ x ∈ s, S σ x = y}
theorem coordinate_closure_mono (h : ∀ σ, ∀ x ∈ s, S σ x ∈ V) : permuted_coordinate_valuation_gap s ≤ V := Submodule.span_le.2 (by rintro _ ⟨σ, x, m, rfl⟩; exact h σ x m)
theorem tensor_action_mem_image (σ : InvariantTensorStabilizer) (h : x ∈ s) : S σ x ∈ permuted_coordinate_valuation_gap s := Submodule.subset_span ⟨σ, x, h, rfl⟩
theorem permuted_coordinates_compatible : matrix_transform_compatible (permuted_coordinate_valuation_gap s) := fun σ _ m => coordinate_closure_mono (V := (permuted_coordinate_valuation_gap s).comap (S σ)) (fun ρ _ a => tensor_action_mem_image (ρ.trans σ) a) m
theorem map_span_mem_2 (σ : InvariantTensorStabilizer) (h : x ∈ Submodule.span ℂ s) : S σ x ∈ permuted_coordinate_valuation_gap s :=
  permuted_coordinates_compatible σ x (Submodule.span_le.2 (fun _ m => tensor_action_mem_image (.refl ℂ) m) h)
theorem linear_map_mem_of_span_1 {M : Type} [AddCommGroup M] [Module ℂ M] (f : complex_coordinate_condition n ℂ →ₗ[ℂ] M) {N : Submodule ℂ M} {ι : Type} {g : ι → complex_coordinate_condition n ℂ}
    (h : ∀ σ i, f (S σ (g i)) ∈ N) (m : y ∈ permuted_coordinate_valuation_gap (Set.range g)) : f y ∈ N :=
  coordinate_closure_mono (V := N.comap f) (fun σ => Set.forall_mem_range.2 (h σ)) m
theorem map_span_range_mem {M : Type} [AddCommGroup M] [Module ℂ M] {τ : ℂ →+* ℂ} (f : complex_coordinate_condition n ℂ →ₛₗ[τ] M) {N : Submodule ℂ M} {ι : Type}
    {g : ι → complex_coordinate_condition n ℂ} (h : ∀ i, f (g i) ∈ N) (m : y ∈ Submodule.span ℂ (Set.range g)) : f y ∈ N :=
  Submodule.span_le (p := N.comap f).2 (Set.range_subset_iff.2 h) m
theorem map_mem_of_subspace_condition (f : complex_coordinate_condition n ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ) (h : ∀ u ∈ U, f (LT.A.intermediate_field_of_polynomial_hypotheses u) ∈ V) (m : y ∈ exists_uniform_bound_of_small_sq_integral U) : f y ∈ V := linear_map_mem_of_span (V := V.comap f).2 h m
theorem subspace_membership_iff {u} : u ∈ aeval_eq_zero_iff_of_prime_relation V ↔ LT.A.intermediate_field_of_polynomial_hypotheses u ∈ V := Iff.rfl
theorem exists_bounded_polynomial_coefficients (h : x = 0) : x ∈ V := h ▸ zero_mem V
theorem coordinate_map_zero_2 : LT.A.intermediate_field_of_polynomial_hypotheses (0 : complex_coordinate_condition n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem ad_mul_vec_mem_invariant_space {U' : Submodule ℂ (complex_coordinate_condition n ℂ)} (h : ∀ t ∈ U', ∀ w ∈ V, B L t w ∈ V) : ∀ u ∈ aeval_eq_zero_iff_of_prime_relation U', ∀ w ∈ aeval_eq_zero_iff_of_prime_relation V, finite_scale_index.ad L ℚ u *ᵥ w ∈ aeval_eq_zero_iff_of_prime_relation V :=
  fun u a w b => (congrArg (· ∈ V) (bilinear_form_transform u w)).mpr (h _ a _ b)
theorem bracket_semilinear_equivariance (σ : InvariantTensorStabilizer) (t x : complex_coordinate_condition n ℂ) : B L t (S σ x) = S σ (B L (S σ.symm t) x) := by rw [action_map_binary_operation, action_symm_cancel]
theorem exists_even_dot_product {𝓜 : Set (Fin r → ℤ)} (c : PairedAnticommutationRelations A) (auxiliary_polynomial_substitution_1 : Aᵀ = A) (r2 : 2 ≤ r) (ne : 𝓜.Nonempty)
    (h : ∀ μ ∈ 𝓜, ∀ l, μ - A *ᵥ Pi.single l (μ l) ∈ 𝓜) (a : LocalPeriodChart A v) : ∃ μ ∈ 𝓜, Even (v ⬝ᵥ μ) := by
  obtain ⟨i, m, o, rfl⟩ := a
  induction o with
  | s m l _ ih =>
    obtain ⟨μ, a, b⟩ := ih
    refine ⟨_, h μ a l, (congrArg Even ?_).mp b⟩
    rw [← sub_sub, sub_dotProduct (_ - m), dotProduct_sub, dotProduct_mulVec, sub_vecMul, single_one_vecMul]
    simp [c.two, row]; ring
  | z =>
    obtain ⟨j, d, e⟩ : ∃ j, i ≠ j ∧ A i j ≠ 0 := by
      by_contra! k
      have := c.con {i} ⟨i, rfl⟩ fun _ a j b => by_contra fun z => b (a ▸ k j (Ne.symm z))
      have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 r2
      exact Set.singleton_ne_univ i ‹_›
    have e' : A j i = A i j := congrFun₂ auxiliary_polynomial_substitution_1 i j
    obtain ⟨δ, δ0, p⟩ := c.pos
    have p1 := congrFun₂ p.isHermitian i j
    have p2 := p.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun z => by simpa [d] using congrFun z i
    simp [mulVec_add, c.two, e', e] at p1 p2
    replace e : A i j = -1 := by
      have := c.neg i j d
      have : -2 < A i j := by rw [p1] at p2; nlinarith [δ0 j]
      omega
    obtain ⟨μ, a⟩ := ne
    by_contra! k
    have shifted_commutator_sandwich_eq_zero := k _ a
    have mul_106 := k _ (h _ a j)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := k _ (h _ (h _ a i) j)
    simp [e, e', c.two, Int.odd_iff] at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    omega

variable (P : ComplexVectorPairData L J E A U)
abbrev W := eventually_zero_of_wronskian_eq_zero L P.e P.f
abbrev specialize_at_vanishing_parameter (i : Fin r) := B L (P.e i) (P.f i)
def matrix_pair_compatible_1 (v : Fin r → ℤ) (x : complex_coordinate_condition n ℂ) : Prop := x ∈ W P ∧ ∀ i, B L (specialize_at_vanishing_parameter P i) x = ((v ᵥ* A) i : ℂ) • x
theorem matrix_pair_basis (i : Fin r) : matrix_pair_compatible_1 P (Pi.single i 1) (P.e i) := ⟨basis_vector_mem i, fun j => by rw [single_one_vecMul]; exact (exi_200 P).he i j⟩
include P in
theorem exists_vec_mul_ne_zero (h : v ≠ 0) : ∃ i, ((v ᵥ* A) i : ℂ) ≠ 0 := by_contra fun z => Top.U.det_ne_zero_of_anticommutation P.operator_relations_of_anticommutation.1
  (exists_vecMul_eq_zero_iff.1 ⟨v, h, funext fun i => Int.cast_eq_zero (α := ℂ).1 (by_contra fun d => z ⟨i, d⟩)⟩)
variable {P}
theorem matrix_pair_compatible_1.tor (h : matrix_pair_compatible_1 P v x) {a : Fin r → ℂ} (e : ∀ i, B L t (P.e i) = a i • P.e i) (f : ∀ i, ∃ b : ℂ, B L t (P.f i) = b • P.f i) :
    B L t x = (∑ k, v k * a k) • x := by
  obtain ⟨m, rfl⟩ : ∃ m, A.map (Int.cast : ℤ → ℂ) *ᵥ m = a := ⟨(A.map Int.cast)⁻¹ *ᵥ a, by
    rw [mulVec_mulVec, mul_nonsing_inv _ (by rw [← Int.cast_det]; exact (Int.cast_ne_zero.2 (Top.U.det_ne_zero_of_anticommutation P.operator_relations_of_anticommutation.1)).isUnit),
      one_mulVec]⟩
  have k : B L (t - ∑ j, m j • specialize_at_vanishing_parameter P j) x = 0 := mem_bilinear_preimage_iff.1 (mem_comap_height_bound bracket_mem_bot_right fun i => by
    obtain ⟨b, f⟩ := f i
    have := eval_complexity_bound (L := L) t (specialize_at_vanishing_parameter P i) (P.e i)
    simp only [eval_complexity_bound t (P.e i), e, f, map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, (exi_200 P).adjoint_intertwining, smul_smul,
      ← add_smul] at this
    obtain rfl : b = -(A.map (Int.cast : ℤ → ℂ) *ᵥ m) i := by
      linear_combination -(2 : ℂ)⁻¹ * smul_left_injective ℂ ((exi_200 P).e0 i) this
    simp only [Submodule.mem_bot, map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, e, f,
      (exi_200 P).he, (exi_200 P).weighted_product_bound, smul_smul, ← Finset.sum_smul, ← sub_smul]
    simp [mulVec, dotProduct, mul_comm]) x h.1
  simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, h.2, smul_smul,
    ← Finset.sum_smul, sub_eq_zero] at k
  rw [k]
  simp only [vecMul, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, map_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm (m _), mul_assoc]
theorem matrix_pair_compatible_1.con_105 (h : matrix_pair_compatible_1 P v x) (cm : complex_matrix_function_condition E) (σ : InvariantTensorStabilizer) : B L (block_mem_lie_algebra_iff J) (S σ x) = (I * (v ⬝ᵥ P.μ σ : ℤ)) • S σ x := by
  rw [bracket_semilinear_equivariance, h.tor (a := fun i => σ.symm (I * P.μ σ i)) (fun i => by rw [← symm_action_action σ (P.e i), ← action_map_binary_operation, LT.A.con_105, map_smul_semilinear])
    fun i => ⟨_, by rw [← symm_action_action σ (P.f i), ← action_map_binary_operation, transformed_vector_eigenvalue P cm, map_smul_semilinear]⟩, map_smul_semilinear]
  simp [dotProduct, Finset.mul_sum, mul_left_comm]
theorem matrix_pair_compatible_1.exi_106 (h : matrix_pair_compatible_1 P v x) (a : S σ x ∈ W P) (e : ∀ i, S σ (specialize_at_vanishing_parameter P i) = -specialize_at_vanishing_parameter P i) : matrix_pair_compatible_1 P (-v) (S σ x) := ⟨a, fun i => by
  have := congrArg (S σ) (h.2 i)
  rw [action_map_binary_operation, e, map_smul_semilinear, map_neg, LinearMap.neg_apply, neg_eq_iff_eq_neg] at this
  rw [this, neg_vecMul, map_intCast, Pi.neg_apply, Int.cast_neg, neg_smul]⟩
theorem matrix_pair_compatible_1.exists_alg_equiv_of_fixed_values (h : matrix_pair_compatible_1 P v x) : matrix_pair_compatible_1 P (-v) (S exists_alg_equiv_of_fixed_values x) := h.exi_106 ((exi_200 P).specialization_mem_wronskian_locus h.1) (exi_200 P).valuation_of_directional_difference
theorem preserves_or_negates_weights (cm : complex_matrix_function_condition E) (p : LT.A.PadicComplexValuation E σ (.refl ℂ)) : (∀ v x, matrix_pair_compatible_1 P v x → matrix_pair_compatible_1 P v (S σ x)) ∨ ∀ v x, matrix_pair_compatible_1 P v x → matrix_pair_compatible_1 P (-v) (S σ x) :=
  have i := fun i => ((exi_200 P).mul_idempotent_both i).exists_integral_commutator_expansion (L := L) ((exi_200 P).matrix_coordinate_polynomial_of_nondegenerate i)
  (LT.A.PadicComplexValuation.exists_rescaled_parameter_bounds cm p.symm).imp (fun k v x h => ⟨(exi_200 P).wronskian_locus_stable cm p h.1, fun j => by
    have := congrArg (S σ) (h.2 j)
    rwa [action_map_binary_operation, (i j).congr k, map_smul_semilinear, map_intCast] at this⟩) fun k v x h =>
      h.exi_106 ((exi_200 P).wronskian_locus_stable cm p h.1) fun j => ((i j).conj (σ := .refl ℂ) k).trans ((exi_200 P).valuation_of_directional_difference j)
variable (P) in
structure EquivariantProjection (p : transform_compatible n ℂ) : Prop where
  mem : ∀ x, p *ᵥ x ∈ W P
  adjoint_commutator_estimate : ∀ x y, p *ᵥ B L x y = B L x (p *ᵥ y)
  id : ∀ x ∈ W P, p *ᵥ x = x
  line : ∀ v x y, v ≠ 0 → matrix_pair_compatible_1 P v x → x ≠ 0 → matrix_pair_compatible_1 P v y → ∃ c : ℂ, c • x = y
  span : W P ≤ Submodule.span ℂ (Set.range (specialize_at_vanishing_parameter P) ∪ {x | x ≠ 0 ∧ ∃ v, v ≠ 0 ∧ LocalPeriodChart A v ∧ matrix_pair_compatible_1 P v x})
variable (blo_104 : J ∈ homogeneous_system_of_integral_extension L)
include blo_104
theorem polynomial_relation_of_integral (id : ∀ x, ∀ y ∈ W P, B L x y ∈ W P) : ∃ p, EquivariantProjection P p := by
  letI := mul_mem_both L ℂ
  letI := la L ℂ
  have := integral_system_member_spec L ℂ blo_104
  let K : LieIdeal ℂ (complex_coordinate_condition n ℂ) := { W P with lie_mem := fun h => id _ _ h }
  have := Top.U.lie_ideal_is_killing K
  have t := exi_200 P
  obtain ⟨H, b, evr_100, blm_100, def_100⟩ := Top.U.lie_generator_cartan_relations (𝔤 := K) (Top.U.det_ne_zero_of_anticommutation P.operator_relations_of_anticommutation.1) P.operator_relations_of_anticommutation.1.two (e := fun i => ⟨P.e i, basis_vector_mem i⟩)
    (f := fun i => ⟨P.f i, coordinate_mem_generated_set i⟩) (fun i z => t.e0 i (congrArg Subtype.val z)) (fun i j => Subtype.ext (P.rel i j).1)
    (fun i j => Subtype.ext ((t.weighted_product_bound i j).trans (by rw [← Int.cast_neg, Int.cast_smul_eq_zsmul]; rfl)))
    (fun i j d => Subtype.ext (t.lie_generators_eq_smul i j d)) (eq_top_iff.2 fun x _ => by
      obtain ⟨y, a, e⟩ := valuation_mixed_terms_le (W := (LieSubalgebra.map K.incl (lieSpan ℂ K (Set.range (fun i => ⟨P.e i, basis_vector_mem i⟩) ∪
        Set.range fun i => ⟨P.f i, coordinate_mem_generated_set i⟩))).toSubmodule) (fun _ a _ b => LieSubalgebra.lie_mem _ a b)
        (fun i => ⟨⟨_, subset_lieSpan (.inl ⟨i, rfl⟩), rfl⟩, _, subset_lieSpan (.inr ⟨i, rfl⟩), rfl⟩) x.2
      exact (Subtype.ext e : y = x) ▸ a)
  obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero⟩ := Top.U.exists_equivariant_killing_projection K
  obtain ⟨ι, _, β, w, hw⟩ := exists_orbit_chart_basis b
  have valuation_div_two_le : ∀ i, (b.h i).1 = specialize_at_vanishing_parameter P i := fun i => by rw [← (b.sl2 i).lie_e_f, blm_100, def_100]; rfl
  have hs : ∀ x ∈ H, x.1 ∈ Submodule.span ℂ (Set.range (specialize_at_vanishing_parameter P)) := fun x m => Submodule.span_le
    (p := (Submodule.span ℂ (Set.range (specialize_at_vanishing_parameter P))).comap K.incl.toLinearMap).2
      (Set.range_subset_iff.2 fun i => Submodule.subset_span ⟨i, (valuation_div_two_le i).symm⟩) (b.coe_cartan_eq_span.le m)
  have k : ∀ v x (a : matrix_pair_compatible_1 P v x) j, β.repr ⟨x, a.1⟩ j ≠ 0 → w j = v := fun v x a j => hw.wt fun z => Subtype.ext (a.tor
    (fun i => by have := congrArg Subtype.val (b.baseSupp_apply_smul_e i z); rw [blm_100] at this; exact this.symm) fun i =>
      (Submodule.mem_span_singleton.1 (Submodule.span_le (p := (ℂ ∙ P.f i).comap ((B L).flip (P.f i))).2
        (Set.range_subset_iff.2 fun j => Submodule.mem_span_singleton.2 ⟨_, (t.weighted_product_bound i j).symm⟩) (hs _ z.2))).imp fun _ => Eq.symm)
  refine ⟨LinearMap.toMatrix' p, fun x => ?_, fun x y => ?_, fun x a => ?_, fun v x y v0 a x0 a' => ?_, fun x a =>
    normalized_relation_descent β (W := (Submodule.span ℂ _).comap K.incl.toLinearMap) (y := ⟨x, a⟩) fun j _ => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]; exact (p1 x).1
  · simp only [LinearMap.toMatrix'_mulVec]; exact projection_eq_of_bracket_eq_zero x y
  · rw [LinearMap.toMatrix'_mulVec]; exact p2 x a
  · obtain ⟨j, d⟩ := Finsupp.ne_iff.1 (β.repr.map_ne_zero_iff.2 fun z : (⟨x, a.1⟩ : K) = 0 => x0 (congrArg Subtype.val z))
    have l : ∀ y (a : matrix_pair_compatible_1 P v y), ∃ c : ℂ, c • (β j).1 = y := fun y a' => (Submodule.mem_span_singleton.1 (normalized_relation_descent β (y := ⟨y, a'.1⟩)
      fun j' d' => hw.inj j j' ((k v x a j d).trans (k v y a' j' d').symm) ((k v x a j d).trans_ne v0) ▸
        Submodule.mem_span_singleton_self _)).imp fun _ => congrArg Subtype.val
    obtain ⟨⟨c, e⟩, c', rfl⟩ := And.intro (l x a) (l y a')
    exact ⟨c' / c, by rw [← e, smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul (e.trans_ne x0))]⟩
  · by_cases z : w j = 0
    · exact Submodule.span_mono Set.subset_union_left (hs _ (hw.tor j z))
    refine Submodule.subset_span (.inr ⟨fun d => β.ne_zero j (Subtype.ext d), w j, z, evr_100 ▸ hw.definable_coordinate_bounds j z, (β j).2, fun i => ?_⟩)
    have := congrArg Subtype.val (hw.isolate_weight_component (b.h' i) j)
    simp only [b.baseSupp_apply_h', evr_100] at this
    rw [← valuation_div_two_le]
    exact this.trans (congrArg (· • (β j).1) (by simp [vecMul, dotProduct]))
variable {p : transform_compatible n ℂ} (R : EquivariantProjection P p)
include R
theorem EquivariantProjection.map_coefficients_of_algebra_compatibility (h : ∀ y ∈ W P, B L x y = 0) : p *ᵥ x = 0 := eq_zero_of_ad_eq_zero blo_104 (ext_iff_mulVec.2 fun y => by
  rw [← bracket_eq_ad_mul_vec_1, prod_linear_combinations_eq_det_smul, ← R.adjoint_commutator_estimate, prod_linear_combinations_eq_det_smul, mulVec_neg, R.adjoint_commutator_estimate, h _ (R.mem y), neg_neg, zero_mulVec])
variable (F : P.Full_1)
include F
theorem EquivariantProjection.exists_common_exceptional_integer (q : ¬ LT.A.PadicComplexValuation E σ (.refl ℂ)) (a : x ∈ W P) : p *ᵥ S σ x = 0 := R.map_coefficients_of_algebra_compatibility blo_104 fun _ b => (exi_200 P).adjoint_commutator_estimate F q a b
theorem EquivariantProjection.dim (cm : complex_matrix_function_condition E) : ∃ d : ℕ, ∀ (k : ℕ) (g : Fin k → complex_coordinate_condition n ℂ), LinearIndependent ℂ g → (∀ i, g i ∈ W P) →
    (∀ σ, LT.A.PadicComplexValuation E σ (.refl ℂ) → ∀ i, S σ (g i) ∈ Submodule.span ℂ (Set.range g)) → finrank ℂ (permuted_coordinate_valuation_gap (Set.range g)) = d * k := by
  obtain ⟨θ, h_le_4518, -, h_loc_18791, h_loc_8123, T, t1, t2⟩ := height_data_reindex cm
  refine ⟨T.card, fun k g li m h => ?_⟩
  have e : permuted_coordinate_valuation_gap (Set.range g) = Submodule.span ℂ (Set.range fun q : T × Fin k => S q.1.1 (g q.2)) :=
    le_antisymm (coordinate_closure_mono fun σ => Set.forall_mem_range.2 fun i => by
      obtain ⟨τ, a, b⟩ := t1 σ
      rw [← action_symm_cancel τ (S σ _), reindex_reindex_1 τ.symm]
      exact Submodule.span_le (p := (Submodule.span ℂ (Set.range fun q : T × Fin k => S q.1.1 (g q.2))).comap (S τ)).2
        (Set.range_subset_iff.2 fun j => Submodule.subset_span ⟨(⟨τ, a⟩, j), rfl⟩) (h (σ.trans τ.symm)
          (fun u c d => τ.symm_apply_eq.2 (h_loc_8123 _ _ b u c d).symm) i))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun q => tensor_action_mem_image _ ⟨_, rfl⟩))
  refine (congrArg (fun V : Submodule ℂ (complex_coordinate_condition n ℂ) => finrank ℂ V) e).trans ((finrank_span_eq_card
    (Fintype.linearIndependent_iff.2 fun c z ⟨ρ, i⟩ => ?_)).trans (by simp))
  have := congrArg (fun u => p *ᵥ S ρ.1.symm u) z
  simp only [map_sum, map_smul_semilinear, mulVec_sum, mulVec_smul, map_zero, mulVec_zero, Fintype.sum_prod_type] at this
  rw [Finset.sum_eq_single_of_mem ρ (Finset.mem_univ ρ) fun σ _ d => Finset.sum_eq_zero fun j _ => by
    rw [reindex_reindex_1, R.exists_common_exceptional_integer blo_104 F (fun q => d (Subtype.ext (t2 _ σ.2 _ ρ.2 (ρ.1.symm_apply_eq.1 (q θ h_le_4518 h_loc_18791))))) (m j), smul_zero]] at this
  simp only [symm_action_action, R.id _ (m _)] at this
  exact (map_eq_zero ρ.1.symm).1 (Fintype.linearIndependent_iff.1 li _ this i)
end finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension
