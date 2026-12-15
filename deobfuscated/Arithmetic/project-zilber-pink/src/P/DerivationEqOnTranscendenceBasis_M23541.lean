import P.ExistsUniformLocalOscillationBound_M89269

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.ArithmeticRepresentations
open Matrix Complex finite_scale_index.L
open NormedSpace (exp)
variable {D : IsHypersurfacePresentation} {x : complex_coordinate_condition D.n ℝ} {u u' : transform_compatible D.n ℂ}

theorem derivation_eq_on_transcendence_basis {𝔸 E : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (l : 𝔸 →ₗ[ℝ] E) (A u : 𝔸)
    (h : ∀ t : ℝ, l (exp (t • -A) * u * exp (t • A)) = 0) : l (u * A - A * u) = 0 := by
  have d := l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_exp_smul_const (-A) (0 : ℝ)).mul_const u).fun_mul (hasDerivAt_exp_smul_const A (0 : ℝ)))
  refine (congrArg l ?_).trans (d.unique ((hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq (.of_forall h)))
  simp only [zero_smul, NormedSpace.exp_zero]
  noncomm_ring
variable (D) in
def is_admissible_complex_matrix (u : transform_compatible D.n ℂ) : Prop := ∀ x ∈ D.X, ∀ v, bounded_lattice_pairs_of_mem D.L (block_mem_lie_algebra_iff x) v → bounded_lattice_pairs_of_mem D.L (block_mem_lie_algebra_iff x) (u *ᵥ v)
open scoped Matrix.Norms.Operator in
theorem admissible_commutator_ad (h : is_admissible_complex_matrix D u) (Z : complex_coordinate_condition D.n ℝ) : is_admissible_complex_matrix D (u * ad D.L ℂ (block_mem_lie_algebra_iff Z) - ad D.L ℂ (block_mem_lie_algebra_iff Z) * u) := fun x m v a => by
  refine sub_eq_zero.1 (derivation_eq_on_transcendence_basis ((((algebra_transform_2 (corrected_block_apply D.L (block_mem_lie_algebra_iff x))).mulVecLin - .id) ∘ₗ (mulVecBilin ℂ ℂ).flip v).restrictScalars ℝ) _ u
    fun t => sub_eq_zero.2 ?_)
  have e : t • ad D.L ℂ (block_mem_lie_algebra_iff Z) = ad D.L ℂ (block_mem_lie_algebra_iff (t • Z)) := by
    rw [show block_mem_lie_algebra_iff (t • Z) = (t : ℂ) • block_mem_lie_algebra_iff Z from funext fun _ => ofReal_mul _ _, ad_smul_of_comm_ring, coe_smul]
  have c : exp (ad D.L ℂ (block_mem_lie_algebra_iff (t • Z))) *ᵥ block_mem_lie_algebra_iff x = block_mem_lie_algebra_iff (exp (ad D.L ℝ (t • Z)) *ᵥ x) := by
    rw [complexify_mul_vec_1, ad_complexification]
    exact congrArg (· *ᵥ block_mem_lie_algebra_iff x) (NormedSpace.map_exp (ofRealHom.mapMatrix : transform_compatible D.n ℝ →+* transform_compatible D.n ℂ)
      (continuous_id.matrix_map continuous_ofReal) _).symm
  have i := exp_mul_exp_neg (ad D.L ℂ (block_mem_lie_algebra_iff (t • Z)))
  have g := map_exp_ad_eq_conj (L := D.L) (block_mem_lie_algebra_iff (t • Z))
  have k := (g.exi_104 i).up (mul_eq_one_comm.1 i) (h _ (exp_ad_mem (t • Z) m) _ (c ▸ g.up i a))
  rw [← c, mulVec_mulVec (block_mem_lie_algebra_iff x), mul_eq_one_comm.1 i, one_mulVec, mulVec_mulVec, mulVec_mulVec] at k
  rw [smul_neg, e]
  exact k
theorem map_coefficients_of_algebra_compatibility {c : complex_coordinate_condition D.n ℂ} (h : is_admissible_complex_matrix D (ad D.L ℂ c)) (m : x ∈ D.X) : D.complex_structure_intertwine x *ᵥ c = 0 := by
  let N : Submodule ℂ (complex_coordinate_condition D.n ℂ) :=
    { carrier := {c | is_admissible_complex_matrix D (ad D.L ℂ c)}
      add_mem' := fun a b x m v k => by rw [ad_add_3, add_mulVec]; exact (a x m v k).add (b x m v k)
      zero_mem' := fun x m v k => by rw [ad_zero_2, zero_mulVec]; exact mulVec_zero _
      smul_mem' := fun s c a x m v k => by
        rw [ad_smul_of_comm_ring, smul_mulVec]; exact (mulVec_smul _ _ _).trans (congrArg (s • ·) (a x m v k)) }
  have id : ∀ c ∈ N, ∀ z, ad D.L ℂ c *ᵥ z ∈ N := fun c a z => by
    rw [pi_eq_sum_univ' z, mulVec_sum]
    refine sum_mem fun i _ => ?_
    rw [mulVec_smul, show (Pi.single i 1 : complex_coordinate_condition D.n ℂ) = block_mem_lie_algebra_iff (Pi.single i 1) from funext fun k => by
      simp [block_mem_lie_algebra_iff, Pi.single_apply, apply_ite ofReal]]
    exact N.smul_mem _ ((congrArg (is_admissible_complex_matrix D) (ad_mul_vec_eq_commutator c _)).mpr (admissible_commutator_ad a _))
  have p : x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ m
  have valuation_det_le_of_span := coordinate_condition_of_mem p
  have wed_100 : ∀ a, corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ a = I • ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ a := fun a => smul_mulVec _ _ _
  have sk : ∀ a b, a ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ b = -((corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ a) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ b) := fun a b => by
    rw [wed_100, wed_100, smul_dotProduct, ad_skew_adjoint, mulVec_smul, dotProduct_smul, smul_neg, neg_neg]
  have def_101 : ∀ c ∈ N, ∀ v, corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ v = -v → v ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ c = 0 := fun c a v e => by
    have k := sk (ad D.L ℂ c *ᵥ v) (block_mem_lie_algebra_iff x)
    rw [bounded_lattice_pairs_of_mem.wt valuation_det_le_of_span (a x m v (by
      simp only [bounded_lattice_pairs_of_mem, algebra_transform_2, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg]; module)), wed_100, ad_mul_vec_self_1, smul_zero,
      mulVec_zero, dotProduct_zero, neg_dotProduct, neg_neg, ad_skew_adjoint, ad_mul_vec_eq_neg_swap, mulVec_neg, dotProduct_neg, neg_neg] at k
    rw [← neg_neg (v ⬝ᵥ _), ← neg_dotProduct, ← e, ← sk, wed_100, mulVec_smul, dotProduct_smul, ← k, smul_zero]
  have nd : ∀ q, (∀ z, z ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ q = 0) → q = 0 := fun q k => eq_zero_of_mulVec_eq_zero (killing_det_ne_zero p)
    (funext fun i => (single_one_dotProduct i _).symm.trans (k _))
  have d1 : corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ c ∈ N := by
    rw [wed_100, ad_mul_vec_eq_neg_swap]; exact N.smul_mem _ (neg_mem (id c h _))
  have d2 : corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ c = -(corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ c) := eq_neg_of_add_eq_zero_left (nd _ fun z => by
    rw [mulVec_add, dotProduct_add, sk, sk, sk, neg_neg, ← sub_eq_add_neg, ← sub_dotProduct]
    exact def_101 c h _ (by rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, valuation_det_le_of_span, neg_sub, mulVec_mulVec]))
  refine (smul_eq_zero.1 ((wed_100 c).symm.trans (nd _ fun z => (dot_killing_mul_vec_eq_trace_2 _ _).trans (isNilpotent_trace_of_isNilpotent
    ⟨2, ext_iff_mulVec.2 fun q => ?_⟩).eq_zero))).resolve_left I_ne_zero
  have r := id _ (id _ d1 q) z
  generalize corrected_block_apply D.L (block_mem_lie_algebra_iff x) *ᵥ c = d at d2 r
  rw [pow_two, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap z (_ *ᵥ q), mulVec_neg, ad_mul_vec_eq_neg_swap d (_ *ᵥ z),
    nd (ad D.L ℂ (_ *ᵥ z) *ᵥ d) fun t => by rw [← neg_eq_zero, ← ad_skew_adjoint, scaled_pairing_comm, def_101 _ (id _ r t) d d2]]
  simp
theorem triv (a : SurjectiveParabolicLieEndomorphism D.L u) (e : u * u' = 1) (h : is_admissible_complex_matrix D u) (Z : complex_coordinate_condition D.n ℝ) (m : x ∈ D.X) :
    D.complex_structure_intertwine x *ᵥ (u *ᵥ block_mem_lie_algebra_iff Z - block_mem_lie_algebra_iff Z) = 0 := map_coefficients_of_algebra_compatibility (fun z k v b => by
  obtain ⟨w, c, rfl⟩ := (Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 (h z k))
    (Submodule.equivMapOfInjective u.mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e))
      (LinearMap.eqLocus (algebra_transform_2 (corrected_block_apply D.L (block_mem_lie_algebra_iff z))).mulVecLin .id)).finrank_eq.symm).ge b
  rw [mulVecLin_apply, mulVec_mulVec, ad_sub_1, sub_mul, ← a]
  exact admissible_commutator_ad h Z z k w c) m
theorem polynomial_uniqueness_on_chart (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) {S : Set (complex_coordinate_condition D.n ℝ)} (s : S ⊆ D.X) (d : ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ x ∈ S, MvPolynomial.eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.X, MvPolynomial.eval (D.co D.y₀ x) P = 0)
    (h : ∀ x ∈ S, (1 - D.exi_101 x) * u * D.exi_101 x = 0) : is_admissible_complex_matrix D u := by
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have k : ∀ x ∈ D.X, (∀ v, bounded_lattice_pairs_of_mem D.L (block_mem_lie_algebra_iff x) v → bounded_lattice_pairs_of_mem D.L (block_mem_lie_algebra_iff D.y₀) (scaled_matrix_intertwining (-ad D.L ℂ (D.co D.y₀ x)) *ᵥ v)) ∧
      (∀ v, bounded_lattice_pairs_of_mem D.L (block_mem_lie_algebra_iff D.y₀) v → bounded_lattice_pairs_of_mem D.L (block_mem_lie_algebra_iff x) (scaled_matrix_intertwining (ad D.L ℂ (D.co D.y₀ x)) *ᵥ v)) ∧
      scaled_matrix_intertwining (ad D.L ℂ (D.co D.y₀ x)) * scaled_matrix_intertwining (-ad D.L ℂ (D.co D.y₀ x)) = 1 := fun x m => by
    obtain ⟨c1, c2, -⟩ := ((ch D).1 _ frame_residual).2 x m
    have curve_point_vanishing_of_fiber_hypotheses := ((weighted_projectors_mul_inverse D).2.2 _ frame_residual).2.1 _ c1
    have g := parabolic_automorphism_of_ad curve_point_vanishing_of_fiber_hypotheses
    have i := scaled_matrix_mul_neg_eq_one curve_point_vanishing_of_fiber_hypotheses
    have t := bounded_lattice_pairs_of_mem.sta_101 (coordinate_condition_of_mem (connectedComponentIn_subset _ _ m)) (g.valuation_det_le_of_span i (coordinate_condition_of_mem D.mem)) (by
      rw [bounded_lattice_pairs_of_mem, ← hypersurface_evaluation_eq]; exact c2.2)
    refine ⟨fun v a => ?_, fun v a => (t _).2 (g.up i a), i⟩
    have := (g.exi_104 i).up (mul_eq_one_comm.1 i) ((t v).1 a)
    rwa [mulVec_mulVec (block_mem_lie_algebra_iff D.y₀), mul_eq_one_comm.1 i, one_mulVec] at this
  intro x m v a
  obtain ⟨w, hw⟩ : ∃ w, scaled_matrix_intertwining (-ad D.L ℂ (D.co D.y₀ x)) *ᵥ v = w := ⟨_, rfl⟩
  have b := hw ▸ (k x m).1 v a
  obtain ⟨P, hP⟩ : ∃ P : complex_coordinate_condition D.n (MvPolynomial (Fin D.n) ℂ), ∀ ξ i, MvPolynomial.eval ξ (P i) =
      (((algebra_transform_2 (corrected_block_apply D.L (block_mem_lie_algebra_iff D.y₀)) - 1) * scaled_matrix_intertwining (-ad D.L ℂ ξ) * u * scaled_matrix_intertwining (ad D.L ℂ ξ)) *ᵥ w) i :=
    ⟨((algebra_transform_2 (corrected_block_apply D.L (block_mem_lie_algebra_iff D.y₀)) - 1).map MvPolynomial.C * scaled_matrix_intertwining (-ad D.L _ MvPolynomial.X) * u.map MvPolynomial.C *
      scaled_matrix_intertwining (ad D.L _ MvPolynomial.X)) *ᵥ (MvPolynomial.C ∘ w), fun ξ i => by
      have e1 : ∀ M : transform_compatible D.n ℂ, (MvPolynomial.aeval ξ).mapMatrix (M.map MvPolynomial.C) = M :=
        fun M => Matrix.ext fun i j => MvPolynomial.aeval_C _ _
      have e2 : (MvPolynomial.aeval (R := ℂ) ξ).mapMatrix (ad D.L _ MvPolynomial.X) = ad D.L ℂ ξ :=
        (AlgebraicFunctions.map_matrix_ad (MvPolynomial.eval ξ) _).trans (congrArg _ (funext fun i => MvPolynomial.eval_X i))
      refine ((MvPolynomial.eval ξ).map_mulVec _ _ i).trans (congrFun (congrArg₂ _ ?_
        (funext fun i => MvPolynomial.eval_C _)) i)
      change (MvPolynomial.aeval (R := ℂ) ξ).mapMatrix _ = _
      simp only [map_mul, scaled_matrix_intertwining, map_add, map_one, map_smul, map_pow, map_neg, e1, e2]⟩
  simp only [← mulVec_mulVec, sub_mulVec, one_mulVec] at hP
  have z := (k x m).2.1 _ (sub_eq_zero.1 (funext fun i => (hP _ i).symm.trans (d _ (fun z c => (hP _ i).trans
    (congrFun (sub_eq_zero.2 ((k z (s c)).1 _ ?_)) i)) x m)))
  · rwa [← hw, mulVec_mulVec v, mulVec_mulVec, (k x m).2.2, one_mulVec, one_mulVec] at z
  have q := (k z (s c)).2.1 w b
  rw [bounded_lattice_pairs_of_mem, ← hypersurface_evaluation_eq] at q ⊢
  have r := congrArg (· *ᵥ scaled_matrix_intertwining (ad D.L ℂ (D.co D.y₀ z)) *ᵥ w) (h z c)
  simp only [← mulVec_mulVec, q, sub_mulVec, one_mulVec, zero_mulVec] at r
  exact (sub_eq_zero.1 r).symm

end finite_scale_index.H.ArithmeticRepresentations
