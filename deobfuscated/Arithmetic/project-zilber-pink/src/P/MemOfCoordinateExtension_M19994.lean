import P.AevalPreservesCongruence_M81515
import P.DistLeOfRareResidueError_M23520
import P.ExistsFixedTripotentOfIdempotent_M72723
import P.FgAdjoinAndIsTranscendenceBasis_M67993

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.PlaneCurveParametrizationData
open Matrix Complex finite_scale_index.L finite_scale_index.ClosedProjectiveEmbedding W
open SiegelGeometry (upper_half_plane_relation toR complex_of_rooted_direction_system)
open IntegralExtensions (InvariantTensorStabilizer)
open Lie (exists_integral_commutator_expansion)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g : ℕ} {L : IntegralLieBracket n} {ι κ K K' : Type} [Fintype ι] [DecidableEq ι] [Field K] [Field K']
theorem mul_vec_mem_of_mem_adjoin (f : K →+* K') {s : Set (Matrix ι ι K)} {B : Subalgebra K' (Matrix ι ι K')} (h : ∀ a ∈ s, a.map f ∈ B) {x}
    (m : x ∈ Algebra.adjoin K s) : x.map f ∈ B := by
  change f.mapMatrix x ∈ B
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact Set.mem_of_eq_of_mem (Matrix.diagonal_map (map_zero f)) (B.algebraMap_mem (f r))
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | mul x y _ _ p q => rw [map_mul]; exact mul_mem p q
omit [Fintype ι] [DecidableEq ι] in
theorem map_matrix_lattice [CharZero K] [CharZero K'] (f : K →+* K') (ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] Matrix ι ι ℚ) (x : complex_coordinate_condition n K) :
    (matrix_lattice_of_coprime_level ρ K x).map f = matrix_lattice_of_coprime_level ρ K' (f ∘ x) := by
  ext i j; simp [matrix_lattice_of_coprime_level, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem weighted_bounds_iff_residue_zero (f : K →+* K') (c : K) (x : κ → K) : f ∘ (c • x) = f c • (f ∘ x) := funext fun _ => map_mul f _ _
def exists_simple_lie_algebra_realization (f : K →+* K') (W : Submodule K' (κ → K')) : Submodule K (κ → K) where
  carrier := {x | f ∘ x ∈ W}
  add_mem' {a b} p q := show f ∘ (a + b) ∈ W from (funext fun _ => map_add f _ _ : f ∘ (a + b) = f ∘ a + f ∘ b) ▸ add_mem p q
  zero_mem' := Set.mem_of_eq_of_mem (x := f ∘ (0 : κ → K)) (funext fun _ => map_zero f) W.zero_mem
  smul_mem' c x p := show f ∘ (c • x) ∈ W from weighted_bounds_iff_residue_zero f c x ▸ W.smul_mem _ p
theorem mem_comap_of_comp_eq {f : K →+* K'} {W : Submodule K' (κ → K')} {x z} (e : f ∘ x = z) (m : z ∈ W) : x ∈ exists_simple_lie_algebra_realization f W := show f ∘ x ∈ W from e ▸ m
theorem comp_rat_cast_eq [CharZero K] (f : K →+* ℂ) (x : complex_coordinate_condition n ℚ) : (f ∘ fun i => (x i : K)) = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) :=
  funext fun _ => (map_ratCast f _).trans (ofReal_ratCast _).symm
theorem base_change_mem_complex_lie {U : RootCorootAxioms n} {x} (m : x ∈ U) : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) ∈ exists_uniform_bound_of_small_sq_integral U := Submodule.subset_span ⟨x, m, rfl⟩
theorem mem_complexification_mono {U V : RootCorootAxioms n} (h : U ≤ V) : exists_uniform_bound_of_small_sq_integral U ≤ exists_uniform_bound_of_small_sq_integral V := linear_map_mem_of_span fun _ m => base_change_mem_complex_lie (h m)
theorem bilinear_vanishes_on_spans {M : Type} [AddCommGroup M] [Module ℂ M] {U V : RootCorootAxioms n} (B : complex_coordinate_condition n ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ →ₗ[ℂ] M)
    (h : ∀ x ∈ U, ∀ z ∈ V, B (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field z)) = 0) : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, ∀ z ∈ exists_uniform_bound_of_small_sq_integral V, B x z = 0 := fun x a _ b =>
  linear_map_mem_of_span (W := LinearMap.ker (B x)) (fun z b => linear_map_mem_of_span (W := LinearMap.ker (B.flip _)) (fun x a => h x a z b) a) b
variable (L) in
def coordinate_bilinear_map : complex_coordinate_condition n ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ := mulVecBilin ℂ ℂ ∘ₗ matrix_to_derivation_polynomial L ℂ
theorem cast_ad_mul_vec (x z : complex_coordinate_condition n ℚ) : ad L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field z) = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (ad L ℚ x *ᵥ z)) := by rw [← real_ad_rat, complexify_ad_mul_vec_1, exists_integral_commutator_expansion]
theorem ad_vanishes_on_extended_subspaces {U V : RootCorootAxioms n} (h : ∀ x ∈ U, ∀ z ∈ V, ad L ℚ z *ᵥ x = 0) : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, ∀ z ∈ exists_uniform_bound_of_small_sq_integral V, ad L ℂ x *ᵥ z = 0 :=
  bilinear_vanishes_on_spans (coordinate_bilinear_map L) fun x a z b => (cast_ad_mul_vec x z).trans (by rw [ad_mul_vec_eq_neg_swap, h x a z b, neg_zero, complex_coordinates_of_rat]; exact funext fun _ => Rat.cast_zero)
theorem spectral_condition_of_level_lattice {V : WeightedIrreducibilityBounds n ℂ} (h : level_lattice_pair L V) : satisfies_spectral_condition L V := ⟨h.1, fun I l s a => eq_bot_iff.2 fun x m => h.2 x (l m) fun y p =>
  a x m _ (ad_mul_vec_eq_neg_swap (L := L) x y ▸ neg_mem (s y p x m))⟩

variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : SiegelGeometry.WittCoordinateLift g} {i : upper_half_plane_relation g ℚ}
theorem level_matrix_product (h : ∀ x ∈ U, ∀ x' ∈ U, ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, ∀ z ∈ exists_uniform_bound_of_small_sq_integral U,
    matrix_lattice_of_coprime_level ρ ℂ (ad D.L ℂ x *ᵥ z) = matrix_lattice_of_coprime_level ρ ℂ x * matrix_lattice_of_coprime_level ρ ℂ z - matrix_lattice_of_coprime_level ρ ℂ z * matrix_lattice_of_coprime_level ρ ℂ x := fun x a z b => sub_eq_zero.1
  (bilinear_vanishes_on_spans ((coordinate_bilinear_map D.L).compr₂ (matrix_lattice_of_coprime_level ρ ℂ) - LinearMap.compl₁₂ (LinearMap.mul ℂ (upper_half_plane_relation g ℂ) - (LinearMap.mul ℂ _).flip) (matrix_lattice_of_coprime_level ρ ℂ) (matrix_lattice_of_coprime_level ρ ℂ)) (fun x a z b =>
    sub_eq_zero.2 (by
      change matrix_lattice_of_coprime_level ρ ℂ (ad D.L ℂ _ *ᵥ _) = matrix_lattice_of_coprime_level ρ ℂ _ * matrix_lattice_of_coprime_level ρ ℂ _ - matrix_lattice_of_coprime_level ρ ℂ _ * matrix_lattice_of_coprime_level ρ ℂ _
      rw [cast_ad_mul_vec]; simp only [complex_coordinates_of_rat, matrix_extension_rat_cast, h x a z b]
      exact (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (by rw [map_mul, map_mul]; rfl))) x a z b)
theorem mapped_action_on_span [CharZero K] (f : K →+* ℂ) {Λ : upper_half_plane_relation g K} {w : complex_coordinate_condition D.n K} (h : ∀ x ∈ U, Λ * matrix_lattice_of_coprime_level ρ K (fun i => x i) -
    matrix_lattice_of_coprime_level ρ K (fun i => x i) * Λ = matrix_lattice_of_coprime_level ρ K (ad D.L K w *ᵥ fun i => x i)) : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U,
      Λ.map f * matrix_lattice_of_coprime_level ρ ℂ x - matrix_lattice_of_coprime_level ρ ℂ x * Λ.map f = matrix_lattice_of_coprime_level ρ ℂ (ad D.L ℂ (f ∘ w) *ᵥ x) :=
  linear_map_mem_of_span (W := LinearMap.eqLocus ((LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) ∘ₗ matrix_lattice_of_coprime_level ρ ℂ) (matrix_lattice_of_coprime_level ρ ℂ ∘ₗ coordinate_bilinear_map D.L (f ∘ w))) fun x m => by
    have := congrArg f.mapMatrix (h x m)
    simp only [map_sub, map_mul, RingHom.mapMatrix_apply, map_matrix_lattice, map_commutator_expansion, comp_rat_cast_eq] at this
    exact this
theorem map_sum_mul_of_mem_subfield (φ : ℂ →ₗ[ℚ] ℚ) (A : transform_compatible n ℚ) (x : complex_coordinate_condition n ℂ) : φ ∘ (A.map (Rat.castHom ℂ) *ᵥ x) = A *ᵥ (φ ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, ← Rat.smul_def]
theorem trace_orthogonality_criterion (h : y ∈ D.X) (t : ∀ b ∈ derivation_residue_set U, ad D.L ℝ y *ᵥ b ∈ derivation_residue_set U) (x : complex_coordinate_condition D.n ℂ) (p : ∀ b ∈ exists_uniform_bound_of_small_sq_integral U, ad D.L ℂ b *ᵥ x = 0)
    (q : ∀ z, (∀ b ∈ exists_uniform_bound_of_small_sq_integral U, ad D.L ℂ b *ᵥ z = 0) → (ad D.L ℂ x * ad D.L ℂ z).trace = 0) : x = 0 := by
  have k : ∀ z ∈ derivation_residue_set (D.exists_common_valuation_denominator U), ad D.L ℝ y *ᵥ z ∈ derivation_residue_set (D.exists_common_valuation_denominator U) := fun z m => mem_centralizer_iff_ad_mul_vec_eq_zero.2 fun b o => by
    rw [exists_section_derivative_matrix, mem_centralizer_iff_ad_mul_vec_eq_zero.1 m b o, mem_centralizer_iff_ad_mul_vec_eq_zero.1 m _ (ad_mul_vec_eq_neg_swap (L := D.L) b y ▸ neg_mem (t b o)), mulVec_zero, add_zero]
  refine funext fun j => (Module.Basis.ofVectorSpace ℚ ℂ).ext_elem fun o => ?_
  change (Module.Basis.ofVectorSpace ℚ ℂ).coord o _ = (Module.Basis.ofVectorSpace ℚ ℂ).coord o 0
  generalize (Module.Basis.ofVectorSpace ℚ ℂ).coord o = φ
  have m : cartier_operator_of_perfect_field (φ ∘ x) ∈ derivation_residue_set (D.exists_common_valuation_denominator U) := rational_cast_mem_real_span (mem_matrix_centralizer_iff.2 fun b o => by
    rw [← map_sum_mul_of_mem_subfield, map_matrix_ad, show Rat.castHom ℂ ∘ b = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field b) from (complex_coordinates_of_rat b).symm, p _ (base_change_mem_complex_lie o)]; exact funext fun _ => map_zero φ)
  refine (Rat.cast_eq_zero (α := ℝ).1 (congrFun (by_contra fun n => (quadratic_form_neg_on_centralizer h n).ne ?_ : cartier_operator_of_perfect_field (φ ∘ x) = 0) j)).trans (map_zero φ).symm
  refine (mul_vec_mem_of_generators (W := LinearMap.ker (dotProductBilin ℝ ℝ (cartier_operator_of_perfect_field (φ ∘ x)) ∘ₗ (scaled_mul_mem_filtration D.L ℝ).mulVecLin))).2 (fun w o => ?_)
    (affine_action_eq_add_double_ad (y := y) _ ▸ add_mem m (Submodule.smul_mem _ _ (k _ (k _ m))))
  have := congrArg (fun c => (φ c : ℝ)) ((dot_killing_mul_vec_eq_trace_2 _ _).trans (q _ fun b u => (ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2
    (ad_vanishes_on_extended_subspaces (fun x a z b => mem_matrix_centralizer_iff.1 a z b) _ (base_change_mem_complex_lie o) b u))))
  change cartier_operator_of_perfect_field (φ ∘ x) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field w = 0
  rw [show scaled_mul_mem_filtration D.L ℂ *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field w) = fun i => ((scaled_mul_mem_filtration D.L ℚ *ᵥ w) i : ℂ) by ext; simp [scaled_mul_mem_filtration, mulVec, dotProduct, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]] at this
  rw [show scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field w = fun i => ((scaled_mul_mem_filtration D.L ℚ *ᵥ w) i : ℝ) by ext; simp [scaled_mul_mem_filtration, mulVec, dotProduct, cartier_operator_of_perfect_field]]
  rw [dotProduct_comm] at this ⊢
  simp only [dotProduct, ← Rat.smul_def, map_sum, map_smul, map_zero] at this
  simpa [dotProduct, cartier_operator_of_perfect_field] using this
theorem cast_commutes_with_matrix_lattice (h : PeriodIsogenyData y U ρ τ i) : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, i.map Rat.cast * matrix_lattice_of_coprime_level ρ ℂ x = matrix_lattice_of_coprime_level ρ ℂ x * i.map Rat.cast := fun x m => sub_eq_zero.1
  ((mapped_action_on_span (Rat.castHom ℂ) (w := 0) (fun x m => by
    rw [ad_zero_2, zero_mulVec, map_zero, matrix_extension_rat_cast]; exact sub_eq_zero.2 (h.im.2.2 x m)) x m).trans (by
      rw [show Rat.castHom ℂ ∘ (0 : complex_coordinate_condition D.n ℚ) = 0 from funext fun _ => map_zero _, ad_zero_2, zero_mulVec, map_zero]))
theorem mem_span_of_mem_matrix_adjoin (h : PeriodIsogenyData y U ρ τ i) {m : ℕ} {σ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible m ℂ} (s : is_subalgebra_orbit_image y U σ) {S : Set (complex_coordinate_condition D.n ℂ)} (l : S ⊆ exists_uniform_bound_of_small_sq_integral U) {x}
    (a : x ∈ exists_uniform_bound_of_small_sq_integral U) (b : matrix_lattice_of_coprime_level ρ ℂ x ∈ Algebra.adjoin ℂ (matrix_lattice_of_coprime_level ρ ℂ '' S ∪ {i.map Rat.cast})) : σ x ∈ Algebra.adjoin ℂ (σ '' S) := by
  have u := h.un m σ s 1
  rw [one_smul] at u
  set F := FreeAlgebra.lift ℂ fun x : U => (ρ x).map (Rat.cast : ℚ → ℂ)
  set F' := FreeAlgebra.lift ℂ fun x : U => σ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x))
  set j := i.map (Rat.cast : ℚ → ℂ)
  have k : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, ∃ p, F p = matrix_lattice_of_coprime_level ρ ℂ x ∧ F' p = σ x := fun x a => (linear_map_mem_of_span (W := (LinearMap.range (F.toLinearMap.prod
    F'.toLinearMap)).comap ((matrix_lattice_of_coprime_level ρ ℂ).prod σ)) (fun x m => ⟨FreeAlgebra.ι ℂ ⟨x, m⟩, Prod.ext ((FreeAlgebra.lift_ι_apply _ _).trans
      ((congrArg _ (complex_coordinates_of_rat x)).trans (matrix_extension_rat_cast ρ ℂ x)).symm) (FreeAlgebra.lift_ι_apply _ _)⟩) a).imp fun _ => Prod.ext_iff.1
  have c : ∀ p, Commute (1 + I • j) (F p) := fun p => (Commute.one_left _).add_left (Commute.smul_left (by
    induction p with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
    | grade1 x => rw [FreeAlgebra.lift_ι_apply, ← matrix_extension_rat_cast, ← complex_coordinates_of_rat]; exact cast_commutes_with_matrix_lattice h _ (base_change_mem_complex_lie x.2)
    | mul a b p q => rw [map_mul]; exact p.mul_right q
    | add a b p q => rw [map_add]; exact p.add_right q) I)
  have sec_103 : j * j = -1 := (map_mul (Rat.castHom ℂ).mapMatrix i i).symm.trans (by rw [h.im.1, map_neg, map_one])
  have z : ∀ b ∈ Algebra.adjoin ℂ (matrix_lattice_of_coprime_level ρ ℂ '' S ∪ {j}), ∃ p, (1 + I • j) * b = (1 + I • j) * F p ∧ F' p ∈ Algebra.adjoin ℂ (σ '' S) :=
    fun b m => by
      induction m using Algebra.adjoin_induction with
      | mem x m =>
        obtain ⟨x, m, rfl⟩ | rfl := m
        · exact (k x (l m)).imp fun p e => ⟨by rw [e.1], Algebra.subset_adjoin ⟨x, m, by rw [e.2]⟩⟩
        · refine ⟨-I • 1, ?_, by rw [map_smul, map_one]; exact Subalgebra.smul_mem _ (one_mem _) _⟩
          rw [map_smul, map_one, mul_smul_comm, mul_one, add_mul, one_mul, smul_mul_assoc, sec_103, smul_add, smul_smul, neg_mul, I_mul_I]; module
      | algebraMap r => exact ⟨algebraMap _ _ r, by rw [AlgHom.commutes], by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r⟩
      | add x y _ _ p q =>
        obtain ⟨p, a, b⟩ := p; obtain ⟨q, a', b'⟩ := q
        exact ⟨p + q, by rw [map_add, mul_add, mul_add, a, a'], map_add F' p q ▸ add_mem b b'⟩
      | mul x y _ _ p q =>
        obtain ⟨p, a, b⟩ := p; obtain ⟨q, a', b'⟩ := q
        exact ⟨p * q, by rw [map_mul, ← mul_assoc, a, (c p).eq, mul_assoc, a', ← mul_assoc, ← (c p).eq, mul_assoc],
          map_mul F' p q ▸ mul_mem b b'⟩
  obtain ⟨p, e, o⟩ := z _ b
  obtain ⟨q, e1, e2⟩ := k x a
  rwa [← e2, sub_eq_zero.1 ((map_sub F' q p).symm.trans (u _ (by rw [map_sub, mul_sub, e1, e, sub_self])))]
theorem fixed_or_fixed_iff_ad_eigenvalue (h : y ∈ D.X) {x : complex_coordinate_condition D.n ℂ} : D.exi_101 y *ᵥ x = x ∨ D.pm y *ᵥ x = x ↔
    ad D.L ℂ (I • block_mem_lie_algebra_iff y) *ᵥ x = x ∨ ad D.L ℂ (I • block_mem_lie_algebra_iff y) *ᵥ x = -x := by
  have c := coordinate_condition_of_mem (pt_mem_of_mem_chart h)
  rw [hypersurface_evaluation_eq, pm_eq_coordinate_eval, ad_smul_of_comm_ring, ← corrected_block_apply, or_comm]
  refine ⟨Or.imp (fun e => by conv_lhs => rw [← e, mulVec_mulVec, mul_transform_eq_of_cube_eq_self c, e]) (bounded_lattice_pairs_of_mem.wt c), Or.imp (fun e => ?_) fun e => ?_⟩
  · rw [algebra_transform_1, smul_mulVec, add_mulVec, ← mulVec_mulVec, e, e]; module
  · rw [algebra_transform_2, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg, e]; module
def lie_hom_of_commutator {V : WeightedIrreducibilityBounds n ℂ} (s : Lie.Sub L V) (σ : complex_coordinate_condition n ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (h : ∀ x ∈ V, ∀ z ∈ V, σ (ad L ℂ x *ᵥ z) = σ x * σ z - σ z * σ x) : exists_subst_hom_preserving_constant s →ₗ⁅ℂ⁆ Matrix ι ι ℂ :=
  ⟨σ ∘ₗ V.subtype, fun {x y} => h _ x.2 _ y.2⟩
theorem ad_mul_vec_commutes_with_cast {ω} (o : ω ∈ finite_scale_index.W.matrix_sequence_congruence D) (z v : complex_coordinate_condition D.n ℂ) :
    ad D.L ℂ z *ᵥ ω.map (Rat.castHom ℂ) *ᵥ v = ω.map (Rat.castHom ℂ) *ᵥ ad D.L ℂ z *ᵥ v := by
  refine (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) ?_).trans (mulVec_mulVec _ _ _).symm)
  refine linear_map_mem_of_span (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulRight ℂ _ ∘ₗ matrix_to_derivation_polynomial D.L ℂ) (LinearMap.mulLeft ℂ _ ∘ₗ matrix_to_derivation_polynomial D.L ℂ))
    (fun q _ => ?_) (mem_cell_iff_scaled_bounds.2 fun _ => trivial)
  change ad D.L ℂ _ * _ = _ * ad D.L ℂ _
  rw [← comp_rat_cast_eq (Rat.castHom ℂ), ← map_matrix_ad, ← Matrix.map_mul, ← Matrix.map_mul]
  rw [o]
theorem auxiliary_polynomial_substitution_1 (t : InvariantTensorStabilizer) (x : complex_coordinate_condition n ℂ) : t ∘ t.symm ∘ x = x := funext fun _ => t.apply_symm_apply _
theorem mem_of_coordinate_extension (hy : y ∈ D.X) (t : InvariantTensorStabilizer) (z : complex_coordinate_condition D.n ℂ) : exists_integral_commutator_expansion D.L ℂ (t ∘ (I • block_mem_lie_algebra_iff y)) (exists_integral_commutator_expansion D.L ℂ (t ∘ (I • block_mem_lie_algebra_iff y))
    (exists_integral_commutator_expansion D.L ℂ (t ∘ (I • block_mem_lie_algebra_iff y)) z)) = exists_integral_commutator_expansion D.L ℂ (t ∘ (I • block_mem_lie_algebra_iff y)) z := by
  have := congrArg (fun A => t ∘ (A *ᵥ (t.symm ∘ z))) (coordinate_condition_of_mem (pt_mem_of_mem_chart hy))
  simp only [corrected_block_apply, ← ad_smul_of_comm_ring, ← mulVec_mulVec] at this
  change t ∘ exists_integral_commutator_expansion _ _ _ (exists_integral_commutator_expansion _ _ _ (exists_integral_commutator_expansion _ _ _ _)) = t ∘ exists_integral_commutator_expansion _ _ _ _ at this
  simpa only [map_commutator_expansion_1, auxiliary_polynomial_substitution_1] using this
theorem smooth_exterior_expression {Z E H V W : WeightedIrreducibilityBounds D.n ℂ} (kronecker_mul_vec_apply_1 : level_lattice_pair D.L V) (s : RationalBoxApproximation (𝔤 := G D.L ℂ) Z E H (exists_subst_hom_preserving_constant kronecker_mul_vec_apply_1.1)) (leibniz_defect_le_1 : exists_uniform_bound_of_small_sq_integral U = Z ⊔ (E ⊔ V)) (t : InvariantTensorStabilizer)
    {l : List (transform_compatible D.n ℂ)} (l1 : ∀ A ∈ l, ∃ Z ∈ exists_uniform_bound_of_small_sq_integral U, ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z)
    (exists_square_decomposition_of_quartic : ∀ w, t ∘ w ∈ W → t ∘ ((l.prod * corrected_block_apply D.L (block_mem_lie_algebra_iff y) * l.prod⁻¹) *ᵥ w) ∈ W) : ∃ α α' : Module.End ℂ (G D.L ℂ),
    LieEndomorphismCompatibility (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : WeightedIrreducibilityBounds D.n ℂ) (exists_subst_hom_preserving_constant kronecker_mul_vec_apply_1.1) α ∧
    LieEndomorphismCompatibility (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : WeightedIrreducibilityBounds D.n ℂ) (exists_subst_hom_preserving_constant kronecker_mul_vec_apply_1.1) α' ∧ α * α' = 1 ∧ α' * α = 1 ∧
      ∀ w ∈ W, exists_integral_commutator_expansion D.L ℂ (α (t ∘ (I • block_mem_lie_algebra_iff y))) w ∈ W := by
  have := kronecker_mul_vec_apply_1.scaled_mul_mem_filtration
  let ψ : transform_compatible D.n ℂ →* Module.End ℂ (G D.L ℂ) := (Matrix.toLinAlgEquiv' (R := ℂ)).toMonoidHom.comp (t : ℂ →+* ℂ).mapMatrix.toMonoidHom
  have k : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, ad D.L ℂ x ^ 3 = 0 →
      LieEndomorphismCompatibility (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : WeightedIrreducibilityBounds D.n ℂ) (exists_subst_hom_preserving_constant kronecker_mul_vec_apply_1.1) (ψ (scaled_matrix_intertwining (ad D.L ℂ x))) := fun Z p q => by
    have q' : ad D.L ℂ (t ∘ Z) ^ 3 = 0 := (congrArg (· ^ 3) (map_matrix_ad (t : ℂ →+* ℂ) Z)).symm.trans
      ((map_pow (t : ℂ →+* ℂ).mapMatrix _ 3).symm.trans (by rw [q, map_zero]))
    have e : ∀ z, ψ (scaled_matrix_intertwining (ad D.L ℂ Z)) z = scaled_matrix_intertwining (ad D.L ℂ (t ∘ Z)) *ᵥ z := fun z => congrArg (· *ᵥ z)
      (show (t : ℂ →+* ℂ).mapMatrix _ = _ by
        rw [scaled_matrix_intertwining, scaled_matrix_intertwining, map_add, map_add, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _),
          Matrix.map_pow, map_matrix_ad, map_inv₀, map_ofNat]; rfl)
    refine s.split_frame_polynomial_bound (leibniz_defect_le_1.le (comp_aut_mem t p)) (fun z : complex_coordinate_condition D.n ℂ => ?_) (fun z : complex_coordinate_condition D.n ℂ => (e z).trans ?_) fun u v => ?_
    · have := congrArg (· *ᵥ z) q'
      simp only [pow_three, ← mulVec_mulVec, zero_mulVec] at this
      exact this
    · rw [scaled_matrix_intertwining, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
    · rw [e, e, e]; exact (parabolic_automorphism_of_ad q').exists_integral_commutator_expansion u v
  obtain ⟨g', e, o, ist_101, ite_101⟩ := List.prod_induction (fun A => ∃ A', A * A' = 1 ∧ SurjectiveParabolicLieEndomorphism D.L A ∧
    LieEndomorphismCompatibility (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : WeightedIrreducibilityBounds D.n ℂ) (exists_subst_hom_preserving_constant kronecker_mul_vec_apply_1.1) (ψ A) ∧
    LieEndomorphismCompatibility (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : WeightedIrreducibilityBounds D.n ℂ) (exists_subst_hom_preserving_constant kronecker_mul_vec_apply_1.1) (ψ A'))
    (fun A B ⟨A', e, o, p, q⟩ ⟨B', e', o', p', q'⟩ => ⟨B' * A', by rw [mul_assoc, ← mul_assoc B, e', one_mul, e], o.mul o',
      map_mul ψ A B ▸ p.mul s.aeval_preserves_congruence p', map_mul ψ B' A' ▸ q'.mul s.aeval_preserves_congruence q⟩)
    ⟨1, mul_one _, fun x => by simp, map_one ψ ▸ LieEndomorphismCompatibility.tendsto_of_flat_valuation_transfer, map_one ψ ▸ LieEndomorphismCompatibility.tendsto_of_flat_valuation_transfer⟩ fun A u => by
      obtain ⟨Z, p, q, rfl⟩ := l1 A u
      exact ⟨_, scaled_matrix_mul_neg_eq_one q, parabolic_automorphism_of_ad q, k Z p q, ad_neg_2 (L := D.L) Z ▸ k _ (neg_mem p) (by rw [ad_neg_2, neg_pow, q, mul_zero])⟩
  refine ⟨_, _, ist_101, ite_101, by rw [← map_mul, e, map_one], by rw [← map_mul, mul_eq_one_comm.1 e, map_one], fun z p => ?_⟩
  have := exists_square_decomposition_of_quartic _ ((auxiliary_polynomial_substitution_1 t z).symm ▸ p)
  rw [inv_eq_right_inv e, corrected_block_apply, ← ad_smul_of_comm_ring, ← o.adjoint_matrix_eq e, ← exists_integral_commutator_expansion, map_commutator_expansion_1, auxiliary_polynomial_substitution_1] at this
  exact Set.mem_of_eq_of_mem (congrArg (exists_integral_commutator_expansion D.L ℂ · z) (map_matrix_mul_vec_1 (t : ℂ →+* ℂ) _ _).symm) this
set_option maxHeartbeats 800000 in
theorem flat_bound_of_surjective_tests (fx : differential_locus_condition) (pair_eq_code_of_equality : ∀ c : ℂ, (∀ σ : InvariantTensorStabilizer, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) {𝔢 : RootCorootAxioms D.n} (d : padic_operator_condition y U 𝔢)
    (m : D.subobject_of_weighted_submodule y = adjoint_conjugate_bracket_coordinates y ⊔ D.aev_100 (D.subobject_of_weighted_submodule y)) (ke : satisfies_spectral_condition D.L (exists_uniform_bound_of_small_sq_integral 𝔢)) (det_is_unit_1 : satisfies_spectral_condition D.L (exists_uniform_bound_of_small_sq_integral U)) (h : PeriodIsogenyData y U ρ τ i) {H : WeightedIrreducibilityBounds D.n ℂ}
    (h1 : Lie.Sub D.L H) (h2 : H ≤ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y))
    (rk : ∀ x ∈ 𝔢, block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) ∈ Submodule.span ℂ {b | ∃ ω ∈ finite_scale_index.W.matrix_sequence_congruence D, ∃ a ∈ H, b = ω.map (Rat.castHom ℂ) *ᵥ a})
    (ht : ∀ W ≤ exists_uniform_bound_of_small_sq_integral (D.aev_100 (D.subobject_of_weighted_submodule y)), (∀ a ∈ H, ∀ w ∈ W, ad D.L ℂ a *ᵥ w ∈ W) → ∀ t : InvariantTensorStabilizer, ∃ l : List (transform_compatible D.n ℂ),
      (∀ A ∈ l, ∃ Z ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y), ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z) ∧
        ∀ w, t ∘ w ∈ W → t ∘ ((l.prod * corrected_block_apply D.L (block_mem_lie_algebra_iff y) * l.prod⁻¹) *ᵥ w) ∈ W)
    (ar : ∀ (N : Submodule ℂ (upper_half_plane_relation g ℂ)) (B : Subalgebra ℂ (upper_half_plane_relation g ℂ)), 1 ∈ N → (∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) →
      (∀ t : InvariantTensorStabilizer, ∀ a ∈ N, a.map t ∈ N) → (complex_of_rooted_direction_system τ).map ofReal ∈ N → (∀ Λ ∈ N, ∀ x ∈ H,
        (∀ z ∈ exists_uniform_bound_of_small_sq_integral U, Λ * matrix_lattice_of_coprime_level ρ ℂ z - matrix_lattice_of_coprime_level ρ ℂ z * Λ = matrix_lattice_of_coprime_level ρ ℂ (ad D.L ℂ x *ᵥ z)) → Λ ∈ B) → ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, matrix_lattice_of_coprime_level ρ ℂ x ∈ B) :
    ∀ 𝔰, 𝔰 = exists_uniform_bound_of_small_sq_integral (D.aev_100 (D.subobject_of_weighted_submodule y)) ⊓ (H ⊔ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y)) → satisfies_spectral_condition D.L 𝔰 ∧ 𝔰 ≤ H ∧
      (∀ a, com_120 D.L a (exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) ⊔ exists_uniform_bound_of_small_sq_integral 𝔢 ⊔ 𝔰) → com_120 D.L a (exists_uniform_bound_of_small_sq_integral U)) ∧ ∀ m (σ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible m ℂ), is_subalgebra_orbit_image y U σ →
        ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, σ x ∈ Algebra.adjoin ℂ (σ '' ↑(exists_uniform_bound_of_small_sq_integral U ⊓ (𝔰 ⊔ exists_uniform_bound_of_small_sq_integral 𝔢))) := by
  have hy := d.2.1.1.1
  have lattice_span_locus_mono : U ≤ D.subobject_of_weighted_submodule y := (le_sup_right.trans d.2.2.1.le).trans (le_sup_right.trans m.ge)
  have zc : ∀ x ∈ adjoint_conjugate_bracket_coordinates y, ∀ z ∈ D.subobject_of_weighted_submodule y, ad D.L ℚ z *ᵥ x = 0 := fun x u => mem_matrix_centralizer_iff.1 u.2
  have leibniz_defect_le_1 : exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y) = exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) ⊔ (exists_uniform_bound_of_small_sq_integral 𝔢 ⊔ exists_uniform_bound_of_small_sq_integral U) := by rw [← Ab.mem_sup_iff_sub_mem, ← Ab.mem_sup_iff_sub_mem, d.2.2.1, ← m]
  obtain ⟨w, tez_100, a₀, a1, e0⟩ := Submodule.mem_sup.1 (show y ∈ derivation_residue_set (adjoint_conjugate_bracket_coordinates y ⊔ 𝔢) ⊔ derivation_residue_set U by
    rw [← derivation_residue_sup, sup_assoc, d.2.2.1, ← m]; exact (small_range_sequence_of_det hy).2.2)
  rw [← d.2.2.1, Ab.mem_sup_iff_sub_mem] at ht ⊢
  rintro _ rfl
  have kronecker_mul_vec_apply_1 := level_lattice_pair_of_spectral_condition det_is_unit_1
  have := kronecker_mul_vec_apply_1.scaled_mul_mem_filtration
  have s : RationalBoxApproximation (𝔤 := G D.L ℂ) (exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y)) (exists_uniform_bound_of_small_sq_integral 𝔢) H (exists_subst_hom_preserving_constant kronecker_mul_vec_apply_1.1) := ⟨fun a p b q => ad_vanishes_on_extended_subspaces zc a p b (leibniz_defect_le_1.ge q),
    ad_vanishes_on_extended_subspaces fun x u z v => mem_matrix_centralizer_iff.1 (d.2.2.2.1 u) z v, level_lattice_pair_of_spectral_condition ke, h1, h2.trans leibniz_defect_le_1.le⟩
  have hom := level_matrix_product fun x a => (h.re.2.2.2.1 x a).2
  have inj := Ab.inj_on_complexification h.re.2.2.1
  have a2 : ∀ (t : InvariantTensorStabilizer) (r : ℂ), t ∘ (r • block_mem_lie_algebra_iff a₀) ∈ exists_uniform_bound_of_small_sq_integral U := fun t r => comp_aut_mem t (Submodule.smul_mem _ r (block_mem_of_residue.2 a1))
  have twm_100 : ∀ (t : InvariantTensorStabilizer) (r : ℂ), t ∘ (r • block_mem_lie_algebra_iff w) ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) ⊔ exists_uniform_bound_of_small_sq_integral 𝔢 ∧ t ∘ (r • block_mem_lie_algebra_iff y) = t ∘ (r • block_mem_lie_algebra_iff w) + t ∘ (r • block_mem_lie_algebra_iff a₀) := fun t r =>
    ⟨Ab.mem_sup_iff_sub_mem.le (comp_aut_mem t (Submodule.smul_mem _ r (block_mem_of_residue.2 tez_100))), funext fun j => by simp [← congrFun e0 j, block_mem_lie_algebra_iff, mul_add]⟩
  have key : ∀ (t : InvariantTensorStabilizer) (r : ℂ), ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, ad D.L ℂ (t ∘ (r • block_mem_lie_algebra_iff y)) *ᵥ x = ad D.L ℂ (t ∘ (r • block_mem_lie_algebra_iff a₀)) *ᵥ x := fun t r x p =>
    (congrArg (ad D.L ℂ · *ᵥ x) (twm_100 t r).2).trans (s.mixed_monomial_coordinate.eq (twm_100 t r).1 p _)
  have sc : ∀ (t : InvariantTensorStabilizer) (r : ℂ), t ∘ (r • block_mem_lie_algebra_iff a₀) = t (r * -I) • t ∘ (I • block_mem_lie_algebra_iff a₀) := fun t r => funext fun j =>
    (congrArg t (show r * _ = r * -I * (I * _) by linear_combination r * block_mem_lie_algebra_iff a₀ j * I_mul_I)).trans (map_mul t _ _)
  let a : InvariantTensorStabilizer → exists_subst_hom_preserving_constant kronecker_mul_vec_apply_1.1 := fun t => ⟨_, a2 t I⟩
  have exists_ring_maps_with_nilpotent_images : ∀ t : InvariantTensorStabilizer, ∀ x (p : x ∈ exists_uniform_bound_of_small_sq_integral U), D.exi_101 y *ᵥ x = x ∨ D.pm y *ᵥ x = x ↔ ⁅a t, (⟨_, comp_aut_mem t p⟩ : exists_subst_hom_preserving_constant kronecker_mul_vec_apply_1.1)⁆ = ⟨_, comp_aut_mem t p⟩ ∨
      ⁅a t, (⟨_, comp_aut_mem t p⟩ : exists_subst_hom_preserving_constant kronecker_mul_vec_apply_1.1)⁆ = -⟨_, comp_aut_mem t p⟩ := fun t x p => by
    have e := (map_commutator_expansion_1 t _ _).trans (key t I _ (comp_aut_mem t p))
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact (fixed_or_fixed_iff_ad_eigenvalue hy).trans (or_congr (t.injective.comp_left.eq_iff.symm.trans e.congr_left)
      (t.injective.comp_left.eq_iff.symm.trans (Eq.congr e (funext fun _ => map_neg t _))))
  have sp : ∀ m (σ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible m ℂ) (p : is_subalgebra_orbit_image y U σ), WeightFiltrationSplitting (Set.range a) (lie_hom_of_commutator kronecker_mul_vec_apply_1.1 σ fun x u => (p x u).1) :=
    fun m σ p => Set.forall_mem_range.2 fun t x e => by
      obtain ⟨x, u, rfl⟩ : ∃ x', ∃ u : x' ∈ exists_uniform_bound_of_small_sq_integral U, x = ⟨_, comp_aut_mem t u⟩ := ⟨_, comp_aut_mem t.symm x.2, Subtype.ext (auxiliary_polynomial_substitution_1 t _).symm⟩
      exact (p x u).2 ((exists_ring_maps_with_nilpotent_images t x u).2 e) t
  let c : InvariantTensorStabilizer → upper_half_plane_relation g ℂ := fun t => (complex_of_rooted_direction_system τ).map ((t : ℂ →+* ℂ).comp ofRealHom) - matrix_lattice_of_coprime_level ρ ℂ (t ∘ ((2 : ℂ) • block_mem_lie_algebra_iff a₀))
  have c1 : ∀ t : InvariantTensorStabilizer, c t ∈ Algebra.adjoin ℂ {matrix_lattice_of_coprime_level ρ ℂ (t ∘ (I • block_mem_lie_algebra_iff a₀)), i.map Rat.cast} := fun t => by
    have k : ∀ r : ℂ, matrix_lattice_of_coprime_level ρ ℂ (t ∘ (r • block_mem_lie_algebra_iff a₀)) ∈ Algebra.adjoin ℂ {matrix_lattice_of_coprime_level ρ ℂ (t ∘ (I • block_mem_lie_algebra_iff a₀)), i.map Rat.cast} := fun r => by
      rw [sc t r, map_smul]; exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _
    refine sub_mem (mul_vec_mem_of_mem_adjoin _ ?_ (h.complex_of_rooted_direction_system a₀ a1 (sub_eq_of_eq_add e0.symm ▸ derivation_residue_set_le_iff.2 (sup_le
      (fun x u => mem_matrix_centralizer_iff.2 fun z v => zc x u z (lattice_span_locus_mono v)) d.2.2.2.1) tez_100))) (k 2)
    rintro _ (rfl | rfl)
    · exact Set.mem_of_eq_of_mem ((map_matrix_lattice _ ρ a₀).trans (by rw [one_smul]; rfl)) (k 1)
    · exact Algebra.subset_adjoin (Or.inr (Matrix.ext fun _ _ => map_ratCast ((t : ℂ →+* ℂ).comp ofRealHom) _))
  have c2 : ∀ t, ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, Commute (matrix_lattice_of_coprime_level ρ ℂ x) (c t) := fun t x p => by
    have := mapped_action_on_span ((t : ℂ →+* ℂ).comp ofRealHom) (w := (2 : ℝ) • y) (fun x p => (Ab.commutator_eq_twice_1 h.re (rational_cast_mem_real_span p)).trans (by
      rw [ad_smul_of_comm_ring, smul_mulVec, map_smul]; rfl)) x p
    rw [show _ ∘ ((2 : ℝ) • y) = t ∘ ((2 : ℂ) • block_mem_lie_algebra_iff y) from funext fun _ => congrArg t (by simp [block_mem_lie_algebra_iff]), key t 2 x p,
      hom _ (a2 t 2) x p] at this
    change _ * (_ - _) = (_ - _) * _
    linear_combination (norm := noncomm_ring) -this
  have isa_101 : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, ∀ p ∈ Algebra.adjoin ℂ (Set.range c), Commute (matrix_lattice_of_coprime_level ρ ℂ x) p := fun x u p v =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute v (Set.forall_mem_range.2 fun t => c2 t x u)
  have coordinate_transform : ∀ p ∈ Algebra.adjoin ℂ (Set.range c), ∀ q ∈ Algebra.adjoin ℂ (Set.range c), Commute p q := fun p u q v =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute v (Set.forall_mem_range.2 fun t =>
      Algebra.commute_of_mem_adjoin_of_forall_mem_commute (c1 t) (by
        rintro _ (rfl | rfl)
        · exact (isa_101 _ (a2 t I) p u).symm
        · exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute u (Set.forall_mem_range.2 fun t =>
            Algebra.commute_of_mem_adjoin_of_forall_mem_commute (c1 t) (by
              rintro _ (rfl | rfl)
              exacts [cast_commutes_with_matrix_lattice h _ (a2 t I), Commute.refl _]))).symm))
  refine And.elim (fun r1 r => ?_) (exists_quartic_duplication_matrix fx s ((linear_map_mem_of_span rk).trans (Submodule.span_le.2 fun _ ⟨ω, o, b, u, e⟩ =>
    Submodule.subset_span (M := G D.L ℂ) ⟨(ω.map (Rat.castHom ℂ)).mulVecLin, b, u, ad_mul_vec_commutes_with_cast o, e⟩)) (μ := fun t : InvariantTensorStabilizer => t ∘ (I • block_mem_lie_algebra_iff y)) (a := a)
    (R := lie_hom_of_commutator kronecker_mul_vec_apply_1.1 _ hom) (fun x z e => Subtype.ext (inj x.2 z.2 e)) (c := c)
    (fun t => ⟨Set.mem_of_eq_of_mem (sub_eq_of_eq_add (twm_100 t I).2) (twm_100 t I).1, mem_of_coordinate_extension hy t⟩) (fun t => (ht _ inf_le_left
      (fun a p b q => (s.power_series_lift_of_generators a (le_sup_left (a := H) p) b q).1) t).elim fun _ l => smooth_exterior_expression kronecker_mul_vec_apply_1 s leibniz_defect_le_1 t l.1 l.2)
    (fun t => ⟨c1 t, fun x => (c2 t _ x.2).symm⟩) (fun x => cast_commutes_with_matrix_lattice h _ x.2) (fun x => ar ((exists_uniform_bound_of_small_sq_integral U).map (matrix_lattice_of_coprime_level ρ ℂ) ⊔
      (Algebra.adjoin ℂ (Set.range c)).toSubmodule) _ (Submodule.mem_sup_right (one_mem (Algebra.adjoin ℂ _))) (fun p u₀ q v₀ => ?_)
        (fun t p u₀ => ?_) ?_ (fun Λ u₀ z v e => ?_) _ x.2) (fun m σ p x q => ?_)
    (d.2.2.2.2.imp fun m ⟨σ, p, q⟩ => ⟨_, sp m σ p, fun x z e => Subtype.ext (q x.2 z.2 e)⟩) (fun W l b k x p => ?_)
    ⟨matrix_to_derivation_polynomial D.L ℂ, fun {x y} => ad_mul_vec_eq_commutator x y⟩ fun x p q => trace_orthogonality_criterion (U := adjoint_conjugate_bracket_coordinates y ⊔ 𝔢) hy (fun b u => block_mem_of_residue.1 (complexify_ad_mul_vec_1 (L := D.L) y b ▸ Ab.mem_sup_iff_sub_mem.ge
      (s.prime_ideal_matrix_lift.sup₂ s.mul_idempotent_both _ (leibniz_defect_le_1.le (block_mem_of_residue.2 (small_range_sequence_of_det hy).2.2)) _ (Ab.mem_sup_iff_sub_mem.le (block_mem_of_residue.2 u))))) x (fun b u => p b (Ab.mem_sup_iff_sub_mem.le u))
        fun z u => q z fun b v => u b (Ab.mem_sup_iff_sub_mem.ge v))
  · exact ⟨spectral_condition_of_level_lattice ⟨fun a p b q => (s.power_series_lift_of_generators a p.2 b q).1, r1⟩, r.1, r.2.1, fun m σ p x u => Algebra.adjoin_mono
      (by rintro _ ⟨z, v, rfl⟩; exact ⟨z.1, ⟨z.2, v⟩, rfl⟩) (r.2.2 m _ (sp m σ p) ⟨x, u⟩)⟩
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    obtain ⟨_, ⟨z, v, rfl⟩, q, v', rfl⟩ := Submodule.mem_sup.1 v₀
    refine Submodule.mem_sup_left ⟨_, kronecker_mul_vec_apply_1.1 x u z v, (hom x u z v).trans ?_⟩
    linear_combination (norm := noncomm_ring) (isa_101 z v p u').eq - (isa_101 x u q v').eq - (coordinate_transform p u' q v').eq
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    refine Set.mem_of_eq_of_mem (map_add (t : ℂ →+* ℂ).mapMatrix _ _) (Submodule.add_mem_sup ⟨_, comp_aut_mem t u, (map_matrix_lattice (t : ℂ →+* ℂ) ρ x).symm⟩
      (mul_vec_mem_of_mem_adjoin (t : ℂ →+* ℂ) (B := Algebra.adjoin ℂ (Set.range c)) (Set.forall_mem_range.2 fun t' => Algebra.subset_adjoin ⟨t'.trans t, ?_⟩) u'))
    exact (congrArg (_ - ·) (map_matrix_lattice (t : ℂ →+* ℂ) ρ _).symm).trans (map_sub (t : ℂ →+* ℂ).mapMatrix _ _).symm
  · exact Set.mem_of_eq_of_mem (add_sub_cancel _ _).symm (Submodule.add_mem_sup ⟨_, a2 1 2, rfl⟩ (Algebra.subset_adjoin ⟨1, rfl⟩))
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    obtain ⟨b, o, q, o', rfl⟩ := Submodule.mem_sup.1 ((sup_assoc (exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y)) _ _).ge (leibniz_defect_le_1.le (h2 v)))
    have k : ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, ad D.L ℂ (x - q) *ᵥ z = 0 := fun z r => by
      rw [ad_sub_1, sub_mulVec, sub_eq_zero]
      refine inj (kronecker_mul_vec_apply_1.1 x u z r) (kronecker_mul_vec_apply_1.1 q o' z r) ((hom x u z r).trans (.trans ?_ ((e z r).trans (congrArg _ (s.mixed_monomial_coordinate.eq o r q)))))
      linear_combination (norm := noncomm_ring) (isa_101 z r p u').eq
    obtain rfl := sub_eq_zero.1 (kronecker_mul_vec_apply_1.2 _ (sub_mem u o') fun z r => by rw [k z r, mulVec_zero])
    exact add_mem (Algebra.subset_adjoin (Or.inl ⟨⟨x, u⟩, s.toh (le_sup_left (a := H) v) u
      (Set.mem_of_eq_of_mem (add_sub_cancel_right b x) o), rfl⟩)) (Algebra.adjoin_mono Set.subset_union_right u')
  · obtain ⟨σ', e⟩ := LinearMap.exists_extend (p := exists_uniform_bound_of_small_sq_integral U) σ.toLinearMap
    replace e : ∀ x : exists_subst_hom_preserving_constant kronecker_mul_vec_apply_1.1, σ' x.1 = σ x := LinearMap.congr_fun e
    refine e x ▸ Algebra.adjoin_mono ?_ (mem_span_of_mem_matrix_adjoin h (S := Subtype.val '' (s.transfer_derivation_bounds : Set (exists_subst_hom_preserving_constant kronecker_mul_vec_apply_1.1))) (fun x u => ⟨fun z v => ?_, fun o t => ?_⟩)
      (fun _ ⟨z, _, r⟩ => r ▸ z.2) x.2 (Set.image_comp _ _ _ ▸ q))
    · rintro _ ⟨_, ⟨z, v, rfl⟩, rfl⟩
      exact ⟨z, v, (e z).symm⟩
    · rw [e ⟨x, u⟩, e ⟨z, v⟩]; exact (e ⁅⟨x, u⟩, ⟨z, v⟩⁆).trans (σ.map_lie _ _)
    · exact (congrArg (· ^ 2) (e ⟨_, comp_aut_mem t u⟩)).trans (p _ ⟨t, rfl⟩ _ ((exists_ring_maps_with_nilpotent_images t x u).1 o))
  · have m768693 := fun {x} => Submodule.mem_iInf (x := x) fun t : InvariantTensorStabilizer => exists_simple_lie_algebra_realization (κ := Fin D.n) (t : ℂ →+* ℂ) W
    refine m768693.1 (invariant_subspace_of_real_part pair_eq_code_of_equality d.2.1 (fun u p v q => m768693.2 fun t => mem_comap_of_comp_eq (map_commutator_expansion_1 t u v) (b _ (l (m768693.1 p t)) _ (m768693.1 q t)))
      (fun t' u p => m768693.2 fun t => mem_comap_of_comp_eq (z := t'.trans t ∘ u) rfl (m768693.1 p (t'.trans t))) (fun u p => m768693.2 fun t => ?_) p) 1
    have r := comp_aut_mem t (block_mem_of_residue.2 (neg_mem (ad_mem_of_mem_derivation_residue d.2.1.1.2.2 u p.1)))
    refine mem_comap_of_comp_eq (.trans ?_ (key t 1 _ r)) (b.symm _ (Set.mem_of_eq_of_mem (sc t 1) (W.smul_mem _ (k t))) _ r)
    rw [one_smul, ← exists_integral_commutator_expansion, ← map_commutator_expansion_1, ← complexify_ad_mul_vec_1, mulVec_neg, ad_sq_eq_neg hy p.2, neg_neg]; rfl

end finite_scale_index.BinaryPolynomial_1.PlaneCurveParametrizationData
