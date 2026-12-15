import P.SubmoduleLimitModel_M97263
import P.TransferInvariantValuationPredicate_M87149
import P.ExistsInjectiveMatrixExtension_M74890
import P.SiegelZilberPinkHeightBound_M91952
import P.CoefficientNormEstimate_M19542

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.M
open Matrix Complex finite_scale_index.Lie finite_scale_index.L finite_scale_index.Top finite_scale_index.Top.U
variable {n r : ℕ} {L : IntegralLieBracket n} {J : complex_coordinate_condition n ℝ} {E : BoundedLieFiltration} {A : Matrix (Fin r) (Fin r) ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem nonempty_normal_level_subgroup (F : BoundedLieFiltration) [FiniteDimensional ℚ F] : Nonempty (NormalLevelSubgroup F) := exists_map_of_projective_relations fun φ =>
  (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ.toRingHom
omit [Fintype ι] [DecidableEq ι] in
theorem galois_action_sum_smul (ρ : complex_coordinate_condition n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (x : complex_coordinate_condition n ℂ) : ρ x = ∑ k, x k • ρ (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul]
omit [Fintype ι] [DecidableEq ι] in
theorem map_binary_specialization (ρ : complex_coordinate_condition n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (σ : ℂ ≃+* ℂ) (x : complex_coordinate_condition n ℂ) :
    (ρ x).map σ = ∑ k, σ (x k) • (ρ (Pi.single k 1)).map σ := by
  rw [galois_action_sum_smul ρ x]; ext; simp [Matrix.sum_apply]
theorem ad_single_mul_vec_single_apply {R : Type} [CommRing R] (i j k : Fin n) : (ad L R (Pi.single i 1) *ᵥ Pi.single j 1) k = L.c i k j := by
  simp [ad, Pi.single_apply, Matrix.sum_apply]
theorem SubmoduleLimitModel.eq_zero_of_representation_eq_zero_1 (R : SubmoduleLimitModel L J E ι) {c : complex_coordinate_condition n ℚ} (z : R.ρ (exists_homogeneous_polynomial_over_algebra ℂ c) = 0) : c = 0 := funext fun k =>
  Rat.cast_eq_zero.1 (congrFun (R.inj _ fun σ => (congrArg R.ρ (funext fun _ => map_ratCast σ _)).trans z) k)
theorem SubmoduleLimitModel.exists_ring_model_of_galois_rat_func (R : SubmoduleLimitModel L J E ι) (cm : complex_matrix_function_condition E) : ∃ g m, Nonempty (Sym_100.SeparatingFormFamily L J g m) := by
  have := cm.1
  obtain ⟨F, _, hF⟩ := exists_real_subfield E
  obtain ⟨K⟩ := nonempty_normal_level_subgroup F
  obtain ⟨g, ρ, z, t, a, b, c, d, e⟩ := M.exists_ring_model_of_galois_rat_func K hF cm.2.2 (B := fun k => R.ρ (Pi.single k 1)) (y := J) cm.2.1 R.exists_uniform_residue_bound
    (fun p => (hF _).2 (R.hm p)) (fun k => by simpa only [Pi.star_single, star_one] using R.ad_kernel_stable (Pi.single k 1)) fun σ => by
      simpa only [map_binary_specialization R.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply, block_mem_lie_algebra_iff] using R.con_105 σ
  obtain ⟨τ, p, q⟩ := period_matrix_positive_and_eigen (e _ rfl).1 (e _ rfl).2
  exact ⟨g, _, ⟨⟨ρ, z, t, τ, Fintype.linearIndependent_iff.2 fun c u => congrFun (R.eq_zero_of_representation_eq_zero_1 ((galois_action_sum_smul _ _).trans ((a c).1 u))),
    fun i j => (a _).2 i j (by rw [← R.lie, galois_action_sum_smul]; simp only [ad_single_mul_vec_single_apply, Rat.cast_intCast]), b, c, d, p, q⟩⟩⟩
theorem exists_invariant_set_family (h : 0 ∈ homogeneous_system_of_integral_extension L) : ∃ g m, Nonempty (Sym_100.SeparatingFormFamily L 0 g m) := by
  obtain ⟨z, T, a, b, c, d⟩ := symplectic_centralizer_condition (Q := -scaled_mul_mem_filtration L ℚ) (by
    have := h.2
    rw [ad_zero_2, zero_pow two_ne_zero, smul_zero, add_zero, mul_one] at this
    convert this using 1
    ext; simp [scaled_mul_mem_filtration])
  have s : ∀ x : complex_coordinate_condition n ℚ, ad L ℚ x = ∑ k, x k • ad L ℚ (Pi.single k 1) := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [ad_sum_1, ad_smul_of_comm_ring]
  refine ⟨n, 1, ⟨⟨fun i => fromBlocks (ad L ℚ (Pi.single i 1)) 0 0 (-(ad L ℚ (Pi.single i 1))ᵀ), fun _ => z, fun _ => 1, T,
    Fintype.linearIndependent_iff.2 fun c u => congrFun (eq_zero_of_ad_eq_zero h ((s c).trans (Matrix.ext fun p q => ?_))),
    fun i j => block_commutator_eq_sum (by rw [← ad_mul_vec_eq_commutator, s]; simp only [ad_single_mul_vec_single_apply]), fun i => block_diag_mem_symplectic_lie _, fun _ => a, fun _ => ⟨fun i => b _ (by
      rw [mul_neg, neg_mul, ← neg_add, ad_skew_adjoint_1, neg_zero]), fun _ => rfl⟩, c, by simpa [SiegelGeometry.is_compatible_complex_structure_1] using d⟩⟩⟩
  simpa [Matrix.sum_apply] using congrFun₂ u (.inl p) (.inl q)

theorem transpose_integer_weight (h : PairedAnticommutationRelations A) {l μ : Fin r → ℤ} (z : μ ≠ 0) (a : LieFactorIsomorphism A l μ) : integer_weight_condition Aᵀ l := by
  have k := h.con {i | ∃ μ, LieFactorIsomorphism A l μ ∧ μ i ≠ 0} ((Function.ne_iff.1 z).imp fun i b => ⟨μ, a, b⟩) fun i ⟨μ, a, b⟩ j c => by
    refine (_root_.em (μ j = 0)).elim (fun y => ⟨μ - Pi.single i (μ i) ᵥ* Aᵀ, fun m m' o o' => ?_, ?_⟩) fun y => ⟨μ, a, y⟩
    · rw [dot_product_reflection]
      convert a _ _ (o.s m i) (o'.s m' i) using 2
      rw [mulVec_transpose, sub_vecMul]
      simp only [Pi.sub_apply, Pi.single_sub]; abel
    · obtain ⟨d, d1, d2⟩ := h.pos
      have := congrFun₂ d2.1 i j
      rw [conjTranspose_apply, star_trivial, mul_diagonal, mul_diagonal] at this
      simpa [y, b] using left_ne_zero_of_mul (this ▸ mul_ne_zero c (d1 j).ne')
  have q : ∀ j m', WeightReflectionOrbit Aᵀ (Aᵀ j) m' → ∀ m, WeightReflectionOrbit A l m → |(Pi.single j 1 - m') ⬝ᵥ (l - m ᵥ* A)| ≤ 1 := fun j m' o => by
    induction o with
    | z =>
      intro m o
      obtain ⟨μ, a, b⟩ := k.ge (Set.mem_univ j)
      have u := a _ _ o (o.s m j)
      have v := a _ _ (o.s m j) o
      rw [sub_add_cancel_left, neg_dotProduct, single_dotProduct] at u
      rw [add_sub_cancel_left, single_dotProduct] at v
      rw [sub_zero, single_dotProduct, one_mul]
      exact (le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs b)).trans ((abs_mul _ _).ge.trans (abs_le'.2 ⟨v, u⟩))
    | s m' i _ ih =>
      intro m o
      have := ih _ (o.s m i)
      rw [add_vecMul, ← sub_sub, dot_product_reflection, sub_sub, mulVec_sub, mulVec_single_one, ← vecMul_transpose] at this
      exact this
  rintro _ ⟨j, m, o, rfl⟩
  simpa only [zero_vecMul, sub_zero] using q j m o 0 .z

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem compatible_lattice_action_lift (P : ComplexVectorPairData L J E A ⊤) (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (cm : complex_matrix_function_condition E) (z : J ≠ 0) {g m} (C : Sym_100.SeparatingFormFamily L J g m) :
    Ab A (Set.range P.μ) := by
  let φ : SiegelGeometry.upper_half_plane_relation g ℚ →+* SiegelGeometry.upper_half_plane_relation g ℂ := (Rat.castHom ℂ).mapMatrix
  obtain ⟨ρ, hρ⟩ : ∃ ρ : complex_coordinate_condition n ℂ →ₗ[ℂ] SiegelGeometry.upper_half_plane_relation g ℂ, ∀ x, ρ x = ∑ k, x k • φ (C.ρ k) :=
    ⟨Fintype.linearCombination ℂ fun k => φ (C.ρ k), fun _ => rfl⟩
  have lie : ∀ x y, ⁅ρ x, ρ y⁆ = ρ (ad L ℂ x *ᵥ y) := fun x y => by
    rw [hρ, hρ, hρ]
    refine (ad_sum_eq_commutator _ (fun i j => ?_) x y).symm
    rw [← map_mul, ← map_mul, ← map_sub, C.lie]
    ext; simp [φ, Matrix.sum_apply]
  have := cm.1
  obtain ⟨K⟩ := nonempty_normal_level_subgroup E
  have inj : ∀ x, ρ x = 0 → x = 0 := fun x q => K.inj (B := fun k (p : _ × _) => (C.ρ k p.1 p.2 : ℂ))
    (fun _ _ => SubfieldClass.ratCast_mem E _) (fun c u => funext (Fintype.linearIndependent_iff.1 C.ind c
      (Matrix.ext fun a b => by rw [Matrix.sum_apply]; exact_mod_cast u (a, b)))) fun t p => by
    simpa [hρ, φ, Matrix.sum_apply] using congrFun₂ q p.1 p.2
  have partial_derivative_relations : ∀ σ : ℂ ≃+* ℂ, Bou_100 A (fun i => ρ (σ ∘ P.e i)) fun i => ρ (σ ∘ P.f i) := fun σ =>
    have r := (ModularBranchData.partial_derivative_relations P cm σ).2
    ⟨fun i j => by rw [lie, lie, ← map_zsmul]; exact congrArg ρ (r.he i j), fun i j => by
      rw [lie, lie, ← map_zsmul]; exact congrArg ρ (r.hf i j), fun i j d => by
      rw [lie, ← ρ.map_zero]; exact congrArg ρ (r.lie_generators_eq_smul i j d)⟩
  have ne := fun σ i q => U.ModularBranchData.eval_ne_zero_iff_eventually P σ i (inj _ q)
  obtain ⟨l, analytic_at_of_local_condition, v, v0, q⟩ := (partial_derivative_relations (RingEquiv.refl ℂ)).wt (V := Fin g ⊕ Fin g → ℂ) P.operator_relations_of_anticommutation.1.two (ne _) ⟨0, P.operator_relations_of_anticommutation.2⟩ fun q =>
    ne _ _ (ext_of_mulVec_single fun i => (LinearMap.congr_fun q _).trans (zero_mulVec _).symm)
  obtain ⟨x, sq, complex_of_rooted_direction_system⟩ : ∃ x : SiegelGeometry.upper_half_plane_relation g ℂ, x * x = -1 ∧ x = (2 : ℂ) • ρ (block_mem_lie_algebra_iff J) + ∑ k, (C.t k : ℂ) • φ (C.z k) := by
    obtain ⟨a, -, -, -, b⟩ := (SiegelGeometry.coefficient_norm_estimate g).1 _ C.mem
    refine ⟨ofRealHom.mapMatrix (SiegelGeometry.complex_of_rooted_direction_system C.τ₀), by rw [← map_mul, a, map_neg, map_one], ?_⟩
    rw [← (b _).1 C.complex_of_rooted_direction_system]
    ext; simp [hρ, φ, block_mem_lie_algebra_iff, Matrix.sum_apply]
  have affine_relation_system_and : ∀ (y : complex_coordinate_condition n ℂ) (c : ℂ), ad L ℂ (block_mem_lie_algebra_iff J) *ᵥ y = c • y → ⁅x, ρ y⁆ = (2 * c) • ρ y := fun y c u => by
    rw [complex_of_rooted_direction_system, add_lie, smul_lie, lie, u, map_smul, smul_smul, hρ y]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, Ring.lie_def (φ _), ← map_mul, (C.exists_common_valuation_denominator _).1, sub_self, smul_zero,
      Finset.sum_const_zero, add_zero]
  have exists_ring_maps_with_nilpotent_images : ∀ σ, LieFactorIsomorphism A l (P.μ σ) := fun σ => by
    have a := fun i => And.intro ((affine_relation_system_and _ _ (P.con_105 σ i)).trans (congrArg (· • _) (by ring : _ = P.μ σ i * (2 * I))))
      ((affine_relation_system_and _ _ (ModularBranchData.weighted_product_bound P cm σ i)).trans (congrArg (· • _) (by ring : _ = -(P.μ σ i * (2 * I)))))
    obtain ⟨c, w⟩ := integer_family_weight_condition.z (A := A) (l := l) (v := σ ∘ v) a (fun u => v0 (funext fun i => σ.map_eq_zero_iff.1 (congrFun u i)))
      fun j => by
        have u := q j
        rw [lie] at u ⊢
        rw [← map_ad_mul_vec]
        refine funext fun i => show (_ *ᵥ _) i = _ from ?_
        have := congrArg σ (congrFun (show ρ (ad L ℂ (P.e j) *ᵥ P.f j) *ᵥ v = _ from u) i)
        generalize ad L ℂ (P.e j) *ᵥ P.f j = y at this ⊢
        simpa [hρ, φ, mulVec, dotProduct, Matrix.sum_apply] using this
    have k : ∀ m, WeightReflectionOrbit A l m → integer_family_weight_condition (Fin g ⊕ Fin g → ℂ) x c A _ _ (P.μ σ) l m := fun m o => by
      induction o with
      | z => exact w
      | s m i _ ih => exact ih.s (partial_derivative_relations σ) P.operator_relations_of_anticommutation.1.two (ne σ) a i
    exact fun m m' o o' => (k m o).exists_rescaled_parameter_bounds (fun w => (mulVec_mulVec _ _ _).trans (by rw [sq, neg_mulVec, one_mulVec])) (k m' o')
  obtain ⟨σ, u⟩ := exists_nonzero_weight_of_nonzero_ideal P blo_104 z
  exact ⟨l, ⟨analytic_at_of_local_condition, transpose_integer_weight P.operator_relations_of_anticommutation.1 u (exists_ring_maps_with_nilpotent_images σ)⟩, Set.forall_mem_range.2 exists_ring_maps_with_nilpotent_images⟩

theorem matrix_growth : matrix_growth_condition_1 := fun _ _ _ blo_104 _ _ _ P cm => ⟨fun h => h.elim (fun e => by subst e; exact exists_invariant_set_family blo_104) fun a =>
  let ⟨_, _, ⟨R⟩⟩ := rep P blo_104 cm a; R.exists_ring_model_of_galois_rat_func cm, fun ⟨_, _, ⟨C⟩⟩ => or_iff_not_imp_left.2 fun z => compatible_lattice_action_lift P blo_104 cm z C⟩
end finite_scale_index.LT.M
