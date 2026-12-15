import P.OrthogonalMatrixSplitting_M54230
import P.DifferentialHeightData_M07810
import P.AdMulResidueEqZero_M41786
import P.EstimateOfSingleDepthWeight_M24278

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace finite_scale_index.analytic_matrix_data.ProjectiveCoordinates
open Matrix Complex Filter Topology finite_scale_index.L
variable {n : ℕ} {L : IntegralLieBracket n} {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ}

theorem map_matrix_ad {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : complex_coordinate_condition n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  refine Matrix.ext fun i j => ?_
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast,
    Function.comp_apply]
theorem aeval_preserves_congruence {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : transform_compatible n R) (x : complex_coordinate_condition n R) :
    φ ∘ (M *ᵥ x) = M.map φ *ᵥ (φ ∘ x) := by
  exact funext fun i => φ.map_mulVec M x i
theorem mem_of_coordinate_extension (φ : ℂ →+* ℂ) {w : complex_coordinate_condition n ℂ} (h : ad L ℂ w ^ 3 = -ad L ℂ w) : ad L ℂ (φ ∘ w) ^ 3 = -ad L ℂ (φ ∘ w) := by
  have := congrArg φ.mapMatrix h
  rwa [map_pow, map_neg, RingHom.mapMatrix_apply, map_matrix_ad] at this
theorem mul_add_eq_iff_of_lt : Function.Injective (exists_positive_trace_ratio : transform_compatible n ℚ → transform_compatible n ℝ) := by
  exact map_injective Rat.cast_injective
theorem adjoint_commutator_estimate {w w' : complex_coordinate_condition n ℝ} (h : ad L ℝ w *ᵥ w' = 0) :
    ad L ℂ (block_mem_lie_algebra_iff w) * ad L ℂ (block_mem_lie_algebra_iff w') = ad L ℂ (block_mem_lie_algebra_iff w') * ad L ℂ (block_mem_lie_algebra_iff w) := by
  rw [← sub_eq_zero, ← ad_mul_vec_eq_commutator, ad_complexification w, ← complexify_mul_vec_1, h]
  exact ad_zero_2
theorem logarithmic_size_estimate {y : complex_coordinate_condition n ℝ} (p : y ∈ homogeneous_system_of_integral_extension L) {w : complex_coordinate_condition n ℂ} (h : ad L ℂ w ^ 3 = -ad L ℂ w) (c : ad L ℝ (re ∘ w) *ᵥ (im ∘ w) = 0)
    (k : ad L ℝ y *ᵥ (im ∘ w) = 0) : w = block_mem_lie_algebra_iff (re ∘ w) := by
  have h' := mem_of_coordinate_extension (starRingEnd ℂ) h
  have e : w = block_mem_lie_algebra_iff (re ∘ w) + I • block_mem_lie_algebra_iff (im ∘ w) := funext fun i => by simp [block_mem_lie_algebra_iff, mul_comm I]
  have e' : starRingEnd ℂ ∘ w = block_mem_lie_algebra_iff (re ∘ w) - I • block_mem_lie_algebra_iff (im ∘ w) := funext fun i => Complex.ext (by simp [block_mem_lie_algebra_iff]) (by simp [block_mem_lie_algebra_iff])
  replace c := adjoint_commutator_estimate c
  generalize re ∘ w = a at *
  generalize im ∘ w = q at *
  have s : (ad L ℝ q)ᵀ * finite_type_of_open_fiber_point L y = -(finite_type_of_open_fiber_point L y * ad L ℝ q) := by
    have c := ad_mul_vec_eq_commutator (L := L) y q
    rw [k, ad_zero_2] at c
    simp only [finite_type_of_open_fiber_point, affine_map_intertwines, two_smul]
    linear_combination (norm := noncomm_ring) 2 * (scaled_mul_mem_filtration L ℝ * (c * ad L ℝ y + ad L ℝ y * c)) -
      transpose_ad_mul_eq_neg_mul_ad (L := L) q * (1 + 2 * ad L ℝ y ^ 2)
  have z : ∀ (r : ℝ) x, ad L ℝ q *ᵥ x = r • x → r • x = 0 := fun r x a => by_contra fun n => by
    have b := (fiber_matrix_pos_def p).dotProduct_mulVec_pos (right_ne_zero_of_smul n)
    have := congrArg (fun M => x ⬝ᵥ M *ᵥ x) s
    simp only [← mulVec_mulVec, neg_mulVec, dotProduct_mulVec x (ad L ℝ q)ᵀ, vecMul_transpose, a, mulVec_smul, smul_dotProduct,
      dotProduct_neg, dotProduct_smul, smul_eq_mul] at this
    exact mul_ne_zero (left_ne_zero_of_smul n) b.ne' (by rw [star_trivial]; linarith)
  rw [e', ad_sub_1, ad_smul_of_comm_ring] at h'
  rw [e, ad_add_3, ad_smul_of_comm_ring] at h
  have : ad L ℂ (block_mem_lie_algebra_iff q) = 0 := matrix_eq_of_eq_on_weight_vectors (h := fun b : Bool => ad L ℂ (block_mem_lie_algebra_iff a) + (if b then I else -I) • ad L ℂ (block_mem_lie_algebra_iff q))
    (fun b => ⟨by cases b <;> simpa only [if_true, if_false, Bool.false_eq_true, neg_smul, ← sub_eq_add_neg], fun b' => by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, c]; module⟩) fun ε v wed_100 => by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, ε.1 true - ε.1 false = 2 * I * r := ⟨(ε.1 true - ε.1 false).im / 2, by
      rcases exi_200 (ε.2 true) with a | a | a <;> rcases exi_200 (ε.2 false) with b | b | b <;> rw [a, b] <;>
        apply Complex.ext <;> norm_num⟩
    have t : ad L ℂ (block_mem_lie_algebra_iff q) *ᵥ v = (r : ℂ) • v := smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
      have a := wed_100 true
      have b := wed_100 false
      simp only [if_true, if_false, Bool.false_eq_true, add_mulVec, smul_mulVec] at a b
      linear_combination (norm := module) a - b + hr • v)
    rw [t, zero_mulVec]
    rw [ad_complexification] at t
    have t1 := z r (re ∘ v) (funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun t i))
    have t2 := z r (im ∘ v) (funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun t i))
    exact funext fun i => Complex.ext (by simpa using congrFun t1 i) (by simpa using congrFun t2 i)
  rw [e, eq_zero_of_ad_eq_zero p this, smul_zero, add_zero]

theorem valuation_comparison_of_linear_forms (h : D.complex_matrix_function_condition y) : ∃ (Y : Type) (_ : Fintype Y) (w : Y → complex_coordinate_condition D.n ℝ) (a₀ : Y) (π : ℂ ≃+* ℂ → Y ≃ Y), w a₀ = y ∧
    Function.Injective w ∧ (∀ a, w a ∈ derivation_residue_set (D.subobject_of_weighted_submodule y)) ∧ (∀ a, D.complex_structure_intertwine (w a) ^ 3 = -D.complex_structure_intertwine (w a) ∧
      ∀ b, D.complex_structure_intertwine (w a) * D.complex_structure_intertwine (w b) = D.complex_structure_intertwine (w b) * D.complex_structure_intertwine (w a)) ∧ ∀ (σ : ℂ ≃+* ℂ) a i, σ (w a i) = w (π σ a) i := by
  have p : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ h.1
  have m := (small_range_sequence_of_det h.1).2.2
  have ci : Function.Injective (block_mem_lie_algebra_iff : complex_coordinate_condition D.n ℝ → _) := fun a b e => funext fun i => ofReal_injective (congrFun e i)
  let Y := {w : complex_coordinate_condition D.n ℝ // w ∈ derivation_residue_set (D.subobject_of_weighted_submodule y) ∧ D.complex_structure_intertwine w ^ 3 = -D.complex_structure_intertwine w}
  have c : ∀ a : Y, D.complex_structure_intertwine a ^ 3 = -D.complex_structure_intertwine a ∧ ∀ b : Y, D.complex_structure_intertwine a * D.complex_structure_intertwine b = D.complex_structure_intertwine b * D.complex_structure_intertwine a :=
    fun a => ⟨a.2.2, fun b => adjoint_commutator_estimate (ad_mul_residue_eq_zero h.2 _ a.2.1 _ b.2.1)⟩
  have := finite_of_commuting_cubic_embedding c fun a b e => Subtype.ext (ci (ad_injective_1 p e))
  have k : ∀ (σ : ℂ ≃+* ℂ) (a : Y), ∃ b : Y, ∀ i, σ (a.1 i) = b.1 i := fun σ a => by
    have r : ∀ f : ℂ →+ ℝ, f ∘ (σ : ℂ →+* ℂ) ∘ block_mem_lie_algebra_iff a.1 ∈ derivation_residue_set (D.subobject_of_weighted_submodule y) := fun f => mem_real_span_of_rational_duals.2 fun φ => mem_real_span_of_rational_duals.1 a.2.1
      (φ ∘ₗ (f.comp ((σ : ℂ →+* ℂ).comp ofRealHom).toAddMonoidHom).toRatLinearMap)
    have c := mem_of_coordinate_extension (σ : ℂ →+* ℂ) a.2.2
    have e := logarithmic_size_estimate p c (ad_mul_residue_eq_zero h.2 _ (r reAddGroupHom) _ (r imAddGroupHom)) (ad_mul_residue_eq_zero h.2 _ m _ (r imAddGroupHom))
    exact ⟨⟨_, r reAddGroupHom, by rw [e] at c; exact c⟩, congrFun e⟩
  choose π hπ using k
  exact ⟨Y, .ofFinite Y, (·.1), ⟨y, m, ad_cube_eq_neg p⟩, fun σ => .ofBijective (π σ) (Finite.injective_iff_bijective.1
    fun a b e => Subtype.ext (ci (funext fun i => σ.injective ((hπ σ a i).trans (e ▸ (hπ σ b i).symm))))), rfl,
    Subtype.val_injective, fun a => a.2.1, c, hπ⟩

theorem local_bound_matrix_image {x : complex_coordinate_condition D.n ℚ} : D.Sub (LinearMap.ker (ad D.L ℚ x).mulVecLin) ∧ ∀ y, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x = 0 →
    y ∈ derivation_residue_set (LinearMap.ker (ad D.L ℚ x).mulVecLin) := by
  refine ⟨fun a (c : ad D.L ℚ x *ᵥ a = 0) b (d : ad D.L ℚ x *ᵥ b = 0) => show ad D.L ℚ x *ᵥ _ = 0 by
    rw [exists_section_derivative_matrix, c, d, ad_zero_2, zero_mulVec, mulVec_zero, add_zero], fun y k => mem_real_span_of_rational_duals.2 fun φ => show ad D.L ℚ x *ᵥ _ = 0 from ?_⟩
  rw [ad_mul_vec_eq_neg_swap, ← linear_map_ad_mul_vec, k, neg_eq_zero]
  exact funext fun _ => map_zero φ
theorem mapped_relation_iff_coeff_eq_zero {α : transform_compatible D.n ℚ} : D.OrderedFamilyIso D α ↔ analytic_on_complex_ball.differential_height_family_condition D (exists_positive_trace_ratio α) := by
  exact ⟨fun h => ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (bijective_mul_vec_and_image_cover h).1.2), hom_intertwines_ad h.2.2⟩, h.2.2.2⟩,
    fun ⟨⟨u, a⟩, b⟩ => ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => u.ne_zero
      (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))))).trans (Fintype.card_fin _), rfl, fun x => mul_add_eq_iff_of_lt (by
        rw [matrix_transform_mul_1, matrix_transform_mul_1, ← ad_rat_cast_2, ← ad_rat_cast_2, a, lifted_matrix_mul_vec]), b⟩⟩
theorem rational_matrix_and_fixed_point (h : D.complex_matrix_function_condition y) {Z : complex_coordinate_condition D.n ℝ} (m : Z ∈ derivation_residue_set (D.subobject_of_weighted_submodule y)) {α : transform_compatible D.n ℚ} (e : exists_positive_trace_ratio α = NormedSpace.exp (ad D.L ℝ Z)) :
    rational_transform_condition_1 D α ∧ exists_positive_trace_ratio α *ᵥ y = y := by
  have fx : ∀ v, ad D.L ℝ Z *ᵥ v = 0 → exists_positive_trace_ratio α *ᵥ v = v := fun v k => by
    rw [e, (N.ContinuousMatrix.exp_ad_mul_vec.1 _ _).1 0 v (k.trans (zero_smul ℝ v).symm), Real.exp_zero, one_smul]
  refine ⟨⟨mapped_relation_iff_coeff_eq_zero.2 (e ▸ exp_ad_preserves_locus D Z), fun x k => funext fun i => Rat.cast_injective (α := ℝ)
    (congrFun ((lifted_matrix_mul_vec α x).symm.trans (fx _ ?_)) i)⟩, fx _ (ad_mul_residue_eq_zero h.2 _ m _ (small_range_sequence_of_det h.1).2.2)⟩
  have : D.subobject_of_weighted_submodule y ≤ LinearMap.ker (ad D.L ℚ x).mulVecLin := sInf_le ⟨local_bound_matrix_image.1, local_bound_matrix_image.2 y (k y h.1)⟩
  rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]
  exact ad_mem_of_mem_derivation_residue (W := ⊥) (fun a c => (real_ad_rat x a).trans ((congrArg cartier_operator_of_perfect_field (this c)).trans (funext fun _ => Rat.cast_zero))) Z m

def eventually_exists_algebraic_model (σ : ℂ ≃+* ℂ) : AddSubgroup (ℝ × ℝ) where
  carrier := {p | σ (Real.cos p.1) = Real.cos p.2 ∧ σ (Real.sin p.1) = Real.sin p.2}
  add_mem' a b := by
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Real.cos_add, Real.sin_add, ofReal_add, ofReal_sub, ofReal_mul,
      map_add, map_sub, map_mul, a.1, a.2, b.1, b.2, and_self]
  zero_mem' := by simp
  neg_mem' a := by
    simp only [Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg, Real.cos_neg, Real.sin_neg, ofReal_neg, map_neg, a.1, a.2, and_self]
section
variable {Y : Type} [Fintype Y] {N : Matrix Y Y ℤ} {t : Y → ℝ}
theorem map_cos_integer_linear_combination {σ : ℂ ≃+* ℂ} {π : Y ≃ Y} (n : ∀ a a', N (π a) (π a') = N a a') (c : ∀ a, σ (Real.cos (t a)) = Real.cos (t (π a)))
    (s : ∀ a, σ (Real.sin (t a)) = Real.sin (t (π a))) (a : Y) :
    σ (Real.cos ((N.map Int.cast).mulVecLin t a)) = Real.cos ((N.map Int.cast).mulVecLin t (π a)) ∧
      σ (Real.sin ((N.map Int.cast).mulVecLin t a)) = Real.sin ((N.map Int.cast).mulVecLin t (π a)) := by
  have k : ∀ a, (t a, t (π a)) ∈ eventually_exists_algebraic_model σ := fun a => ⟨c a, s a⟩
  have : ∑ a', N a a' • (t a', t (π a')) ∈ eventually_exists_algebraic_model σ := sum_mem fun a' _ => (eventually_exists_algebraic_model σ).zsmul_mem (k a') _
  rwa [show ∑ a', N a a' • (t a', t (π a')) = ((N.map Int.cast).mulVecLin t a, (N.map Int.cast).mulVecLin t (π a)) from
    Prod.ext (by simp [Prod.fst_sum, mulVec, dotProduct]) (by
      simp only [Prod.snd_sum, Prod.smul_snd, zsmul_eq_mul (t _), ← n a]
      exact π.sum_comp fun a' => (N (π a) a' : ℝ) * t a')] at this
variable (N t) in
theorem exponential_weight_shift_identity (ε ε' : Y → ℂ) : exp (∑ a, (N.map Int.cast).mulVecLin t a * ε a) =
    exp (∑ a', t a' * ∑ a, N a a' * (ε a - ε' a)) * exp (∑ a, (N.map Int.cast).mulVecLin t a * ε' a) := by
  refine (congrArg exp (sub_eq_iff_eq_add.1 ?_)).trans (exp_add _ _)
  simp only [← Finset.sum_sub_distrib, ← mul_sub, mulVecLin_apply, mulVec, dotProduct, map_apply, ofReal_sum, ofReal_mul,
    ofReal_intCast]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end
theorem tor (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (h : D.complex_matrix_function_condition y) : (∀ i, IsAlgebraic ℚ (y i)) ∧ ∃ (Y : Type) (_ : Fintype Y)
    (Z : (Y → ℝ) →ₗ[ℝ] complex_coordinate_condition D.n ℝ) (Λ : Set (Y → ℝ)), y ∈ LinearMap.range Z ∧ (∀ t, Z t ∈ derivation_residue_set (D.subobject_of_weighted_submodule y)) ∧ Dense Λ ∧
    (∀ t ∈ Λ, ∃ α, exists_positive_trace_ratio α = NormedSpace.exp (ad D.L ℝ (Z t))) ∧
    (∃ x ∈ D.subobject_of_weighted_submodule y, ∀ t α, exists_positive_trace_ratio α = NormedSpace.exp (ad D.L ℝ (Z t)) → α ∈ Algebra.adjoin ℚ {ad D.L ℚ x}) ∧ ∀ x ∈ D.subobject_of_weighted_submodule y,
      ∃ (N : (Y → ℝ) →ₗ[ℝ] Y → ℝ) (U : Set (Y → ℝ)), IsOpen U ∧ Dense U ∧ (∀ t ∈ Λ, N t ∈ Λ) ∧ ∀ t ∈ U, ∀ α,
        exists_positive_trace_ratio α = NormedSpace.exp (ad D.L ℝ (Z (N t))) → Algebra.adjoin ℚ {α} = Algebra.adjoin ℚ {ad D.L ℚ x} := by
  classical
  obtain ⟨Y, _, w, a₀, π, wei_121, wi, transport_cartan_weight, c, hπ⟩ := valuation_comparison_of_linear_forms h
  refine ⟨fun i => is_algebraic_of_countable_orbit_1 a2 (Set.countable_range fun a => (w a i : ℂ)) fun σ => ⟨_, wei_121 ▸ (hπ σ a₀ i).symm⟩, ?_⟩
  let K : Subring (Y → ℝ) := ⨅ (σ : ℂ ≃+* ℂ) (a : Y), RingHom.eqLocus ((σ : ℂ →+* ℂ).comp (ofRealHom.comp
    (Pi.evalRingHom (fun _ => ℝ) a))) (ofRealHom.comp (Pi.evalRingHom (fun _ => ℝ) (π σ a)))
  have hK : ∀ b, b ∈ K ↔ ∀ (σ : ℂ ≃+* ℂ) a, σ (b a) = b (π σ a) := fun b => by
    simp only [K, Subring.mem_iInf]; rfl
  clear_value K
  have h_loc_12387 : ∀ r : ℚ, (fun _ => (r : ℝ)) ∈ K := fun r => (hK _).2 fun σ _ => by rw [ofReal_ratCast, map_ratCast]
  have transform_generated_degree := vanishing_of_torsion_vanishing K h_loc_12387 fun a b e =>
    (Function.ne_iff.1 (wi.ne e)).elim fun i e => ⟨fun a => w a i, (hK _).2 fun σ a => hπ σ a i, e⟩
  obtain ⟨Λ, h_arg_9761, hΛ⟩ := lam K transform_generated_degree fun f m => (hK _).2 fun σ a => by
    rw [Pi.inv_apply, Pi.inv_apply, ofReal_inv, ofReal_inv, map_inv₀, (hK _).1 m]
  have := finite_differential_height_data Y
  have algebraic_relation_of_cofinite_specializations : ∀ B : transform_compatible D.n ℚ, B.map (Rat.cast : ℚ → ℂ) = (exists_positive_trace_ratio B).map ofReal := fun B =>
    Matrix.ext fun i j => (ofReal_ratCast _).symm
  have sZ : ∀ (t : Y → ℝ) (ε : DifferentialHeightData Y) v, (∀ a, D.complex_structure_intertwine (w a) *ᵥ v = ε.1 a • v) →
      (ad D.L ℝ (Fintype.linearCombination ℝ w t)).map ofReal *ᵥ v = (∑ a, t a * ε.1 a) • v := fun t ε v wed_100 => by
    rw [← ad_complexification, show block_mem_lie_algebra_iff (Fintype.linearCombination ℝ w t) = ∑ a, (t a : ℂ) • block_mem_lie_algebra_iff (w a) from funext fun i => by
      simp [block_mem_lie_algebra_iff, Fintype.linearCombination_apply], ad_sum_1, sum_mulVec, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ => by rw [ad_smul_of_comm_ring, smul_mulVec, ← smul_smul, ← wed_100]; rfl
  have finite_type_countable_fibre_relations : ∀ t, Fintype.linearCombination ℝ w t ∈ derivation_residue_set (D.subobject_of_weighted_submodule y) := fun t => sum_mem fun a _ => Submodule.smul_mem _ _ (transport_cartan_weight a)
  have z0 : Fintype.linearCombination ℝ w (Pi.single a₀ 1) = y := by simp [wei_121]
  have r2 : ∀ b ∈ K, ∃ x, cartier_operator_of_perfect_field x = Fintype.linearCombination ℝ w b := fun b hb => by
    choose x hx using fun i => fixed_of_rational_approximation a2 (c := (Fintype.linearCombination ℝ w b i : ℝ)) fun σ => by
      simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul,
        map_sum, map_mul, hπ, (hK _).1 hb]
      exact (π σ).sum_comp fun a => (b a : ℂ) * w a i
    exact ⟨x, funext fun i => ofReal_injective ((ofReal_ratCast _).trans (hx i))⟩
  have s1 := fun t α (e : exists_positive_trace_ratio α = _) ε v wed_100 => (congrArg (· *ᵥ v) ((algebraic_relation_of_cofinite_specializations α).trans (congrArg (·.map ofReal) e))).trans
    (real_exp_mul_complex_eigenvector _ (sZ t ε v wed_100))
  have s2 := fun b x (e : cartier_operator_of_perfect_field x = _) ε v wed_100 => (congrArg (· *ᵥ v) ((algebraic_relation_of_cofinite_specializations _).trans (congrArg (·.map ofReal)
    ((ad_rat_cast_2 x).symm.trans (congrArg (ad D.L ℝ) e))))).trans (sZ b ε v wed_100)
  refine ⟨Y, inferInstance, Fintype.linearCombination ℝ w, Λ, ⟨_, z0⟩, finite_type_countable_fibre_relations, h_arg_9761, fun t ht => ?_, ?_, fun x hx => ?_⟩
  · have k : ∀ σ : ℂ ≃+* ℂ, ((NormedSpace.exp (ad D.L ℝ (Fintype.linearCombination ℝ w t))).map ofReal).map (σ : ℂ →+* ℂ) =
        (NormedSpace.exp (ad D.L ℝ (Fintype.linearCombination ℝ w t))).map ofReal := fun σ => matrix_eq_of_eq_on_weight_vectors c fun ε v wed_100 => by
      obtain ⟨v, rfl⟩ : ∃ u, v = (σ : ℂ →+* ℂ) ∘ u := ⟨σ.symm ∘ v, funext fun i => (σ.apply_symm_apply _).symm⟩
      let ε' : DifferentialHeightData Y := ⟨fun a => σ.symm (ε.1 (π σ a)), fun a => by rw [← map_pow, ε.2, map_neg]⟩
      rw [real_exp_mul_complex_eigenvector _ (sZ t ε _ wed_100), ← aeval_preserves_congruence, real_exp_mul_complex_eigenvector _ (sZ t ε' v fun a => funext fun i => σ.injective ?_)]
      · refine funext fun i => (map_mul σ _ _).trans (congrArg (· * σ (v i)) ?_)
        rw [exp_sum, exp_sum, map_prod, ← (π σ).prod_comp fun a => exp (t a * ε.1 a)]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [residue_eval_of_small_pderiv (ε.2 _), residue_eval_of_small_pderiv (ε'.2 a)]
        simp only [ε', map_add, map_mul, map_sub, map_pow, map_one, RingEquiv.apply_symm_apply, (hK _).1 ((hΛ t).1 ht).1 σ a,
          (hK _).1 ((hΛ t).1 ht).2 σ a]
      · refine (congrFun (aeval_preserves_congruence (σ : ℂ →+* ℂ) _ v) i).trans ?_
        rw [IsHypersurfacePresentation.complex_structure_intertwine, map_matrix_ad, show (σ : ℂ →+* ℂ) ∘ block_mem_lie_algebra_iff (w a) = block_mem_lie_algebra_iff (w (π σ a)) from funext (hπ σ a), ← IsHypersurfacePresentation.complex_structure_intertwine, wed_100]
        simp [ε']
    choose α hα using fun i j => fixed_of_rational_approximation a2 fun σ => congrFun (congrFun (k σ) i) j
    exact ⟨of α, Matrix.ext fun i j => ofReal_injective ((ofReal_ratCast _).trans (hα i j))⟩
  · obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := gen fun p : DifferentialHeightData Y × DifferentialHeightData Y => p.1.1 - p.2.1
    obtain ⟨b, k, m⟩ := transform_generated_degree.exists_mem_open u1 mem_subfield_of_algebraic_sequence.nonempty
    obtain ⟨x, e⟩ := r2 b k
    refine ⟨x, mem_residue_set_iff.1 (e ▸ finite_type_countable_fibre_relations b), fun t α a => exists_spanning_families_of_power_bound c (fun ε ε' s => ?_) (fun ε v wed_100 => ⟨s2 b x e ε v wed_100, s1 t α a ε v wed_100⟩)
      (Algebra.self_mem_adjoin_singleton ℚ α)⟩
    rw [sub_eq_zero.1 (triple_sub_one_mul_eq_zero b m (ε, ε') (by simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, s, sub_self, exp_zero]))]
  let V : RootCorootAxioms D.n := ⟨⟨⟨{x | ∃ b ∈ K, cartier_operator_of_perfect_field x = Fintype.linearCombination ℝ w b}, fun ⟨b, p, q⟩ ⟨b', p', q'⟩ => ⟨b + b', add_mem p p',
    by rw [perfect_field_map_add, map_add, q, q']⟩⟩, 0, zero_mem _, (funext fun _ => Rat.cast_zero).trans (map_zero _).symm⟩,
    fun r x ⟨b, p, q⟩ => ⟨(r : ℝ) • b, mul_mem (h_loc_12387 r) p, by rw [map_smul, ← q]; exact funext fun _ => Rat.cast_mul _ _⟩⟩
  obtain ⟨b, k, e⟩ := (sInf_le ⟨fun a ⟨b, _, q⟩ a' ⟨b', _, q'⟩ => mem_residue_set_iff.1 (by
    rw [← real_ad_rat, q, q', ad_mul_residue_eq_zero h.2 _ (finite_type_countable_fibre_relations b) _ (finite_type_countable_fibre_relations b')]; exact zero_mem _), z0 ▸ (derivation_residue_set V).closed_of_finiteDimensional.closure_subset
      (map_mem_closure (LinearMap.continuous_of_finiteDimensional _) (transform_generated_degree _) fun b k => (r2 b k).elim fun x e =>
        e ▸ rational_cast_mem_real_span ⟨b, k, e⟩)⟩ : D.subobject_of_weighted_submodule y ≤ V) hx
  obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ := exists_equivariant_pairing_data a2 ((hK b).1 k)
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := gen fun (p : DifferentialHeightData Y × DifferentialHeightData Y) a' => ∑ a, N a a' * (p.1.1 a - p.2.1 a)
  refine ⟨(N.map (Int.cast : ℤ → ℝ)).mulVecLin, U, u1, mem_subfield_of_algebraic_sequence, fun t ht => ?_, fun t ht α a => ?_⟩
  · have := fun σ => map_cos_integer_linear_combination (n1 σ) ((hK _).1 ((hΛ t).1 ht).1 σ) ((hK _).1 ((hΛ t).1 ht).2 σ)
    exact (hΛ _).2 ⟨(hK _).2 fun σ a => (this σ a).1, (hK _).2 fun σ a => (this σ a).2⟩
  have s := fun ε ε' : DifferentialHeightData Y => exponential_weight_shift_identity N t ε.1 ε'.1
  refine le_antisymm (exists_spanning_families_of_power_bound c (fun ε ε' p => ?_) fun ε v wed_100 => ⟨s2 b x e ε v wed_100, s1 _ α a ε v wed_100⟩)
    (exists_spanning_families_of_power_bound c (fun ε ε' p => (power_growth_estimate_of_le_pow ε ε').2 (congrFun (triple_sub_one_mul_eq_zero t ht (ε, ε') ?_))) fun ε v wed_100 => ⟨s1 _ α a ε v wed_100, s2 b x e ε v wed_100⟩)
  · simp only [s ε ε', (power_growth_estimate_of_le_pow ε ε').1 p, mul_zero, Finset.sum_const_zero, exp_zero, one_mul]
  · exact (mul_eq_right₀ (exp_ne_zero _)).1 ((s ε ε').symm.trans p)

theorem exp_ad_mem_closure (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (h : D.complex_matrix_function_condition y) : (∀ x ∈ D.subobject_of_weighted_submodule y, ∀ O ∈ 𝓝 (1 : transform_compatible D.n ℝ), ∃ α, HasComplexityBound D α y x ∧ exists_positive_trace_ratio α ∈ O) ∧
    ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (exists_positive_trace_ratio '' {α | ∃ x ∈ D.subobject_of_weighted_submodule y, double_block_equiv D α y x}) := by
  obtain ⟨-, Y, _, Z, Λ, ⟨t₀, z0⟩, finite_type_countable_fibre_relations, h_arg_9761, r1, ⟨x₀, m, r2⟩, add_le_mul_add_div⟩ := tor a2 h
  have cF := (N.ContinuousMatrix.exp_ad_mul_vec.2 D).1.comp Z.continuous_of_finiteDimensional
  refine ⟨fun x hx O o => ?_, fun s => ?_⟩
  · obtain ⟨N, U, u1, mem_subfield_of_algebraic_sequence, n, k⟩ := add_le_mul_add_div x hx
    obtain ⟨t, a, c, d⟩ := h_arg_9761.exists_mem_open (isOpen_interior.inter u1) (mem_subfield_of_algebraic_sequence.inter_open_nonempty _ isOpen_interior
      ⟨0, mem_interior_iff_mem_nhds.2 ((cF.comp N.continuous_of_finiteDimensional).continuousAt.preimage_mem_nhds (t := O)
        (by simpa [ad_zero_2] using o))⟩)
    obtain ⟨α, e⟩ := r1 _ (n t a)
    exact ⟨α, ⟨(rational_matrix_and_fixed_point h (finite_type_countable_fibre_relations _) e).1, h, (rational_matrix_and_fixed_point h (finite_type_countable_fibre_relations _) e).2, hx, k t d α e⟩, e ▸ (interior_subset c :)⟩
  · rw [show s • y = Z (s • t₀) by rw [map_smul, z0]]
    exact map_mem_closure (f := fun t => NormedSpace.exp (ad D.L ℝ (Z t))) cF (h_arg_9761 _) fun t a => (r1 t a).imp fun α e =>
      ⟨⟨x₀, m, (rational_matrix_and_fixed_point h (finite_type_countable_fibre_relations _) e).1, (rational_matrix_and_fixed_point h (finite_type_countable_fibre_relations _) e).2, r2 t α e⟩, e⟩

section
variable {g g' : transform_compatible D.n ℚ}
theorem rational_matrix_mul_inv (h : rational_transform_condition_1 D g) : g * g⁻¹ = 1 := by
  exact mul_nonsing_inv g (Ne.isUnit fun z => (mapped_relation_iff_coeff_eq_zero.1 h.1).1.1.ne_zero
    (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero])))
theorem matrix_mul_inv_and_inv_mul (h : rational_transform_condition_1 D g) : rational_transform_condition_1 D g⁻¹ := by
  have e := rational_matrix_mul_inv h
  have e' := (matrix_transform_mul_1 _ _).symm.trans ((congrArg exists_positive_trace_ratio e).trans trace_ratio_one)
  refine ⟨mapped_relation_iff_coeff_eq_zero.2 ⟨⟨isUnit_det_of_left_inverse e', SurjectiveParabolicLieEndomorphism.exi_104 (mapped_relation_iff_coeff_eq_zero.1 h.1).1.2 e'⟩, fun y hy => ?_⟩, fun x k => ?_⟩
  · obtain ⟨x, m, rfl⟩ := (bijective_mul_vec_and_image_cover h.1).2 hy
    rwa [mulVec_mulVec, mul_eq_one_comm.1 e', one_mulVec]
  · conv_lhs => rw [← h.2 x k, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]
theorem matrix_cast_mul_1 (h : rational_transform_condition_1 D g) (h' : rational_transform_condition_1 D g') : rational_transform_condition_1 D (g * g') := by
  obtain ⟨⟨a, b⟩, c⟩ := mapped_relation_iff_coeff_eq_zero.1 h.1
  obtain ⟨⟨a', b'⟩, c'⟩ := mapped_relation_iff_coeff_eq_zero.1 h'.1
  exact ⟨mapped_relation_iff_coeff_eq_zero.2 (matrix_transform_mul_1 g g' ▸ ⟨⟨det_mul (exists_positive_trace_ratio g) _ ▸ a.mul a', SurjectiveParabolicLieEndomorphism.mul b b'⟩, fun y m => mulVec_mulVec y _ (exists_positive_trace_ratio g') ▸ c _ (c' y m)⟩),
    fun x k => by rw [← mulVec_mulVec, h'.2 x k, h.2 x k]⟩
theorem complexity_bound_conjugate (h : rational_transform_condition_1 D g) {x : complex_coordinate_condition D.n ℚ} (k : HasComplexityBound D g' y x) : HasComplexityBound D (g * g' * g⁻¹) (exists_positive_trace_ratio g *ᵥ y) (g *ᵥ x) := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ := k
  have e := rational_matrix_mul_inv h
  have e' := mul_eq_one_comm.1 e
  have m := (group_module_condition_2 D D g _ y h.1 (lie_compatible_of_small_range (small_range_sequence_of_det mul_106.1))).2.2.2.1
  refine ⟨matrix_cast_mul_1 (matrix_cast_mul_1 h shifted_commutator_sandwich_eq_zero) (matrix_mul_inv_and_inv_mul h), ⟨h.1.2.2.2 y mul_106.1, Submodule.span_eq_bot.2 ?_⟩, by
    rw [mulVec_mulVec, ← matrix_transform_mul_1, mul_assoc, e', mul_one, matrix_transform_mul_1, ← mulVec_mulVec, ad_mul_vec_eq_inclusion_mul_ad_mul_projection], m ▸ ⟨x, scaled_product_le_scaled_sq, rfl⟩, ?_⟩
  · rw [m]
    rintro _ ⟨_, ⟨a, p, rfl⟩, _, ⟨b, q, rfl⟩, rfl⟩
    exact (SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion h.1.2.2.1 a b).symm.trans (by rw [Submodule.span_eq_bot.1 mul_106.2 _ ⟨a, p, b, q, rfl⟩, mulVec_zero])
  · let φ := AlgHom.ofLinearMap (LinearMap.mulLeftRight ℚ (g, g⁻¹)) ((congrArg (· * g⁻¹) (mul_one g)).trans e) fun a b => by
      simp only [LinearMap.mulLeftRight_apply]
      linear_combination (norm := noncomm_ring) -(g * a * e' * b * g⁻¹)
    rw [SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq h.1.2.2.1 e]
    exact (φ.map_adjoin_singleton _).symm.trans ((congrArg (Subalgebra.map φ) connected_invariant_open_comparison).trans (φ.map_adjoin_singleton _))
end

theorem sum_eval_partial_derivatives (h : y ∈ D.X) {W : Submodule ℝ (complex_coordinate_condition D.n ℝ)} (e : ∀ᶠ x in 𝓝[D.X] y, x - y ∈ W) : D.pp y ≤ W := by
  rintro _ ⟨w, rfl⟩
  obtain ⟨f, f1, f2⟩ := exists_strict_deriv_exp_action (matrix_to_derivation_polynomial D.L ℝ) 0 y
  simp only [zero_mulVec, add_zero, zero_add] at f1 f2
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
  have t : Tendsto (fun v => NormedSpace.exp (matrix_to_derivation_polynomial D.L ℝ v) *ᵥ y) (𝓝 0) (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using f2.continuousAt.tendsto, .of_forall fun v => exp_ad_mem v h⟩
  have := (l.toContinuousLinearMap.hasFDerivAt.comp 0 f2.hasFDerivAt).unique ((hasFDerivAt_const (l y) 0).congr_of_eventuallyEq
    ((t.eventually e).mono fun v k => sub_eq_zero.1 ((map_sub l _ _).symm.trans ((Submodule.mem_dualAnnihilator l).1 hl _ k))))
  rw [mulVecLin_apply, ad_mul_vec_eq_neg_swap, map_neg, ad_eq_structure_matrix, ← f1, neg_eq_zero]
  exact congrArg (· w) this
theorem mem_residue_set_of_plane_le (h : y ∈ D.X) {U : RootCorootAxioms D.n} (s : D.Sub U) (p : D.pp y ≤ derivation_residue_set U) : y ∈ derivation_residue_set U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l hl => ?_
  have u := (killing_det_ne_zero (R := ℝ) D.mem).isUnit
  obtain ⟨z, hz⟩ : ∃ z, ∀ v, l v = v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ z := ⟨(scaled_mul_mem_filtration D.L ℝ)⁻¹ *ᵥ fun i => l (Pi.single i 1), fun v => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul l _ _⟩
  have k : scaled_mul_mem_filtration D.L ℝ * (ad D.L ℝ y * ad D.L ℝ z * ad D.L ℝ y) = scaled_mul_mem_filtration D.L ℝ * 0 := exists_endomorphism_of_transcendence_basis fun a b => by
    have := (Submodule.mem_dualAnnihilator l).1 hl _ (lie_sub_of_sub s _ (p ⟨b, rfl⟩) _ (p ⟨a, rfl⟩))
    change l (ad D.L ℝ (ad D.L ℝ y *ᵥ b) *ᵥ ad D.L ℝ y *ᵥ a) = 0 at this
    rw [hz, ad_skew_adjoint, ad_mul_vec_eq_neg_swap _ z, ad_skew_adjoint] at this
    simpa [← mulVec_mulVec, mulVec_neg] using this
  replace k := congrArg (fun M => (ad D.L ℝ y * M).trace) (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel k)
  simp only [mul_zero, trace_zero] at k
  rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, ← pow_three', (mem_homogeneous_system_1 h).1, neg_mul, trace_neg, neg_eq_zero] at k
  rw [hz, dot_killing_mul_vec_eq_trace_2, k]

theorem analytic_estimate_of_common_zero_bound (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (lv : F.CanonicalHeights_1) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (c2 : F.card_common_zeros_le_of_not_dvd) : orthogonal_splitting_polynomial_estimate := by
  refine fun D => ⟨fun y h => ⟨(tor a2 h).1, exp_ad_mem_closure a2 h⟩, fun g h => ⟨matrix_mul_inv_and_inv_mul h, mapped_relation_iff_coeff_eq_zero.1 h.1, fun _ => matrix_cast_mul_1 h,
    fun _ _ _ => complexity_bound_conjugate h⟩, fun γ m => ?_, fun c h Z m => ?_, fun U t e c h => ?_⟩
  · have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
    have a := (((lv D 3).1 γ).1 m).1
    obtain ⟨U, -, t, e⟩ := (lie_normalizer_reduction_1 D ⊤ _).1 ⟨frame_residual, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩
    replace e : D.analytic_sequence_of_auxiliary_hypotheses U D.y₀ = D.X := e.trans (Set.sep_eq_self_iff_mem_true.2 fun _ _ => mem_derivation_residue_set_top)
    refine ⟨(lv D 3).2 γ a, fun x k => (c2 D U _ γ m t (e ▸ a.2)).2 x (mem_matrix_centralizer_iff.2 fun u hu => ?_)⟩
    rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]
    exact ((lie_normalizer_reduction_1 D U _).2 t).2.2 _ _ (lie_compatible_of_small_range ⟨frame_residual, local_bound_matrix_image.1, local_bound_matrix_image.2 _ (k _ frame_residual)⟩)
      (fun v b => ⟨b.1, sub_mem (local_bound_matrix_image.2 _ (k _ b.1)) (local_bound_matrix_image.2 _ (k _ frame_residual))⟩) hu
  · have sp : MatrixTopology.analytic_continuity_criterion := fun D y h => closure_mono (Set.image_mono fun _ k => k.elim fun _ k => k.2.1) ((exp_ad_mem_closure a2 h).2 _)
    have := map_mem_closure₂ (f := fun a b : transform_compatible D.n ℝ => a * b) (u := exists_positive_trace_ratio '' {g | rational_transform_condition_1 D g}) continuous_mul (MatrixTopology.mem_closure_rational_image h sp)
      (MatrixTopology.mem_closure_rational_image (exp_ad_mem ((-2⁻¹ : ℝ) • Z) h) sp) (by
        rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
        exact ⟨_, matrix_cast_mul_1 p q, matrix_transform_mul_1 a b⟩)
    beta_reduce at this
    rwa [(MatrixTopology.smul_mem_of_ne_zero ((mem_fiber_iff (mem_homogeneous_system_1 h)).1 m) _).sq_le_sum_norm_pow_sq (mem_homogeneous_system_1 h) rfl, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← ad_neg_2,
      ← ad_add_3, ← neg_smul, ← add_smul, show (- -2⁻¹ + - -2⁻¹ : ℝ) = 1 by norm_num, one_smul] at this
  · have w : ∀ x ∈ D.X, x - D.y₀ ∈ derivation_residue_set U := fun x m => (e.ge m).2
    refine ⟨sInf_le ⟨t.1.2.1, mem_residue_set_of_plane_le h t.1.2.1 (sum_eval_partial_derivatives h (eventually_mem_nhdsWithin.mono fun x m =>
      sub_sub_sub_cancel_right x c D.y₀ ▸ sub_mem (w x m) (w c h)))⟩, fun S s V v k => ?_⟩
    obtain ⟨O, o, m, le⟩ := mem_nhdsWithin.1 s
    have r : ∀ x ∈ D.X ∩ O, x ∈ derivation_residue_set V := fun x b => (derivation_residue_set V).closed_of_finiteDimensional.closure_subset_iff.2
      (fun y q => derivation_residue_set_le_iff.2 (k y (le ⟨q.1, q.2.2.1⟩) q.2.2) (small_range_sequence_of_det q.2.2.1).2.2)
      (o.inter_closure ⟨b.2, (polynomial_continuity_condition_holds_1 D).2.2 ⊤ x ⟨b.1, fun _ _ _ _ => trivial, mem_derivation_residue_set_top⟩⟩)
    exact (((lie_normalizer_reduction_1 D U _).2 t).1 c (e.ge h)).2 V v (inf_le_right.trans (sum_eval_partial_derivatives h (mem_of_superset
      (inter_mem_nhdsWithin _ (o.mem_nhds m)) fun x b => sub_mem (r x b) (r c ⟨h, m⟩))))

end finite_scale_index.analytic_matrix_data.ProjectiveCoordinates
