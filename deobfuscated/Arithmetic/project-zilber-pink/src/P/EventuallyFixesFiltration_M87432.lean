import P.ComplexStructureFactorIdentities_M90045

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension
open Matrix finite_scale_index.LT finite_scale_index.LT.A finite_scale_index.Lie finite_scale_index.L Complex Submodule
open Top (BoundedLieFiltration FermionicVacuumRelations)
variable {D : IsHypersurfacePresentation} {E : BoundedLieFiltration} {p : FermionicVacuumRelations D E} {x : complex_coordinate_condition D.n ℂ} {𝔱 : RootCorootAxioms D.n}

theorem eventually_fixes_filtration (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (K : Subfield ℂ) (k : Countable K) {c : ℂ} (h : ∀ σ : InvariantTensorStabilizer, (∀ e ∈ K, σ e = e) → σ c = c) : c ∈ K := by
  obtain ⟨-, a, b⟩ := a2 K k
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, s, rfl⟩; exact h σ s))
  have x : ∀ i, IsAlgebraic K (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, s, -, ⟨L, _, l1, exists_square_decomposition_of_quartic⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h _ (s _)]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨q, e⟩ := IntermediateField.mem_bot.1 (exists_square_decomposition_of_quartic 0 1)
  exact (e.trans (div_one c) : q.1 = c) ▸ q.2
theorem weighted_trace_comparison (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (cm : complex_matrix_function_condition E) {K : BoundedLieFiltration} (l : K ≤ E) {c : ℂ} (h : ∀ σ : InvariantTensorStabilizer, (∀ e ∈ K, σ e = e) → σ c = c) : c ∈ K :=
  have := cm.1
  eventually_fixes_filtration a2 K.toSubfield ((Module.finBasis ℚ E).equivFun.injective.comp (IntermediateField.inclusion_injective l)).countable h
theorem analytic_condition_adjoin_imaginary_unit (i : IsIntegral ℚ I) : complex_matrix_function_condition (IntermediateField.adjoin ℚ {I}) := by
  have m := IntermediateField.mem_adjoin_simple_self ℚ I
  refine ⟨IntermediateField.adjoin.finiteDimensional i, ⟨I, m, by simp⟩, fun σ a k => ?_⟩
  induction k using IntermediateField.adjoin_induction with
  | mem a k =>
    obtain rfl : a = I := k
    obtain e | e : σ I = I ∨ σ I = -I := sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, I_sq, map_neg, map_one])
    exacts [⟨e.symm ▸ m, by simp [e]⟩, ⟨e.symm ▸ neg_mem m, by simp [e]⟩]
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
theorem coordinate_vanishes_of_orthogonal {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {𝓜 : Set (Fin r → ℤ)} {v : Fin r → ℤ} (c : PairedAnticommutationRelations A) (auxiliary_polynomial_substitution_1 : Aᵀ = A)
    (ne : ∃ μ ∈ 𝓜, μ ≠ 0) (h : ∀ μ ∈ 𝓜, ∀ l, μ - A *ᵥ Pi.single l (μ l) ∈ 𝓜) (z : ∀ μ ∈ 𝓜, v ⬝ᵥ μ = 0) (l) : (v ᵥ* A) l = 0 := by
  have u := c.con {l | ∃ μ ∈ 𝓜, μ l ≠ 0} (let ⟨μ, a, b⟩ := ne; let ⟨l, d⟩ := Function.ne_iff.1 b; ⟨l, μ, a, d⟩)
    fun i ⟨μ, a, b⟩ j d => (eq_or_ne (μ j) 0).elim (fun e => ⟨_, h μ a i, by
      show μ j - A j ⬝ᵥ Pi.single i (μ i) ≠ 0
      rw [dotProduct_single, e, zero_sub, neg_ne_zero, show A j i = A i j from congrFun₂ auxiliary_polynomial_substitution_1 i j]
      exact mul_ne_zero d b⟩) fun e => ⟨μ, a, e⟩
  obtain ⟨μ, a, b⟩ := u.ge (Set.mem_univ l)
  have := z _ (h μ a l)
  rw [dotProduct_sub, z μ a, zero_sub, neg_eq_zero, dotProduct_mulVec, dotProduct_single] at this
  exact (mul_eq_zero.1 this).resolve_right b
theorem mem_tangent_iff_orthogonal (al : p.box_parametrization_principle) : x ∈ T p ↔ ∀ σ, B D.L (S σ (block_mem_lie_algebra_iff D.y₀)) x = 0 := by
  refine ⟨fun h σ => bilinear_vanishes_on_subspace (matrix_transform_compatible_tensor p σ _ (base_point_mem_locus p)) h, fun h => mem_of_pairing_zero fun t a => ?_⟩
  let V := LinearMap.ker (dotProductEquiv ℂ _ (scaled_mul_mem_filtration D.L ℂ *ᵥ B D.L t x))
  refine eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero_iff.1 (all p (V := V) fun j σ y m => ?_))
  obtain ⟨q, R⟩ := polynomial_relation_of_integral D.mem (bilinear_map_preserves_weight_space p j)
  refine mem_comap.1 (R.span.trans ((span_le (p := V.comap (S σ))).2 fun y c => ?_) m)
  show (scaled_mul_mem_filtration D.L ℂ *ᵥ B D.L t x) ⬝ᵥ S σ y = 0
  rw [dotProduct_comm]
  obtain ⟨i, rfl⟩ | ⟨-, v, v0, -, w⟩ := c
  · have := ad_skew_adjoint (L := D.L) t (S σ (specialize_at_vanishing_parameter (p.P j) i)) x
    rw [← bracket_eq_ad_mul_vec_1, bilinear_vanishes_on_subspace a (matrix_transform_compatible_tensor p σ _ (specialized_coefficient_mem p j i)), zero_dotProduct, eq_comm, neg_eq_zero] at this
    exact this
  obtain ⟨τ, d⟩ : ∃ τ, v ⬝ᵥ (p.P j).μ τ ≠ 0 := by_contra fun z => by
    obtain ⟨l, analytic_at_of_local_condition⟩ := exists_vec_mul_ne_zero (p.P j) v0
    exact analytic_at_of_local_condition (Int.cast_eq_zero.2 (coordinate_vanishes_of_orthogonal (𝓜 := Set.range (p.P j).μ) (p.P j).operator_relations_of_anticommutation.1 (p.prime_power_move_estimate j).2.1
      (Set.exists_range_iff.2 (p.prime_power_move_estimate j).2.2.2) (Set.forall_mem_range.2 fun τ l => al j τ _ ⟨_, .s 0 l .z, by simp⟩)
      (Set.forall_mem_range.2 fun τ => by_contra fun d => z ⟨τ, d⟩) l))
  have e := congrArg (fun u => S σ (S τ.symm u)) (w.con_105 p.cm τ)
  simp only [action_map_binary_operation, map_smul_semilinear, symm_action_action] at e
  refine pairing_eq_zero_of_weight_sum_ne_zero (b := 0) e ?_ ((add_zero _).trans_ne ((map_ne_zero σ).2 ((map_ne_zero τ.symm).2
    (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 d)))))
  rw [eval_complexity_bound, bilinear_vanishes_on_subspace (matrix_transform_compatible_tensor p σ _ (matrix_transform_compatible_tensor p _ _ (base_point_mem_locus p))) a, reindex_reindex_1, h]
  simp
theorem lie_subspace_eq_tangent_annihilator (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (al : p.box_parametrization_principle) (b : ContainsSpecialLinear_1 D D.y₀ 𝔱) : 𝔱 = aeval_eq_zero_iff_of_prime_relation (T p) :=
  have le : 𝔱 ≤ aeval_eq_zero_iff_of_prime_relation (T p) := fun _ m => (mem_tangent_iff_orthogonal al).2 fun σ => commutator_mem_scalar_extension (V := ⊥) (fun u c w d => by
    rw [← bilinear_form_transform, (b.2.1 u).1 c w d]; exact coordinate_map_zero_2) (stabilizer_maps_root_space σ _ (root_coordinate_mem.2 b.1.2.2)) (mem_image_subspace_iff.2 m)
  le.antisymm fun a m => (b.2.1 a).2 fun c d => (mem_iff_ad_vanishes a2 a).1 m c (le d)
theorem centralizer_eq_self {c} (b : ContainsSpecialLinear_1 D c 𝔱) : D.exists_common_valuation_denominator 𝔱 = 𝔱 := Submodule.ext fun a =>
  mem_matrix_centralizer_iff.trans ((b.2.1 a).trans (forall₂_congr fun x _ => by rw [ad_mul_vec_eq_neg_swap, neg_eq_zero])).symm
theorem basis_vector_is_eigenvector (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) {a} (m : a ∈ aeval_eq_zero_iff_of_prime_relation (T p)) (j i) : ∃ l ∈ E, B D.L (A.intermediate_field_of_polynomial_hypotheses a) ((p.P j).e i) = l • (p.P j).e i := by
  obtain ⟨l, e⟩ := (mem_coordinate_space_iff p).1 m j (.refl ℂ) i
  replace e : B D.L (A.intermediate_field_of_polynomial_hypotheses a) ((p.P j).e i) = l • (p.P j).e i := e.symm
  refine ⟨l, weighted_trace_comparison a2 p.cm le_rfl fun σ s => ?_, e⟩
  have := congrArg (S σ) e
  rw [action_map_binary_operation, matrix_action_invariant, map_smul_semilinear, show S σ ((p.P j).e i) = (p.P j).e i from funext fun k => s _ ((exi_200 _).mul_idempotent_both i k), e] at this
  exact (smul_left_injective ℂ ((exi_200 _).e0 i) this).symm
theorem map_coordinate_eq_smul (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) {K : BoundedLieFiltration} (le : K ≤ E) (j i) {Γ : Set (complex_coordinate_condition D.n ℚ)} (g : aeval_eq_zero_iff_of_prime_relation (T p) ≤ span ℚ Γ) (g' : ∀ a ∈ Γ, a ∈ aeval_eq_zero_iff_of_prime_relation (T p))
    (h : ∀ a ∈ Γ, ∀ l ∈ E, B D.L (A.intermediate_field_of_polynomial_hypotheses a) ((p.P j).e i) = l • (p.P j).e i → l ∈ K) : E ≤ K := fun z h_le_963 => weighted_trace_comparison a2 p.cm le fun σ s => by
  have t := exi_200 (p.P j)
  have h2 : B D.L (specialize_at_vanishing_parameter (p.P j) i) ((p.P j).e i) ≠ 0 := (t.adjoint_intertwining i).trans_ne (smul_ne_zero two_ne_zero (t.e0 i))
  have ind : ∀ V : Submodule ℂ (complex_coordinate_condition D.n ℂ), (∀ a ∈ Γ, A.intermediate_field_of_polynomial_hypotheses a ∈ V) → specialize_at_vanishing_parameter (p.P j) i ∈ V := fun V h =>
    linear_map_mem_of_span.2 (fun u c => (span_le (p := aeval_eq_zero_iff_of_prime_relation V)).2 h (g c)) ((recover_compatible_subspace a2 (matrix_transform_compatible_tensor p)).ge (specialized_coefficient_mem p j i))
  obtain ⟨a, m, l, lE, analytic_at_of_local_condition, e⟩ : ∃ a ∈ Γ, ∃ l ∈ E, l ≠ 0 ∧ B D.L (A.intermediate_field_of_polynomial_hypotheses a) ((p.P j).e i) = l • (p.P j).e i := by_contra fun z =>
    h2 (ind (LinearMap.ker ((B D.L).flip ((p.P j).e i))) fun a m => let ⟨l, lE, e⟩ := basis_vector_is_eigenvector a2 (g' a m) j i
      e.trans (smul_eq_zero_of_left (by_contra fun d => z ⟨a, m, l, lE, d, e⟩) _))
  obtain ⟨c, hc⟩ := mem_span_singleton.1 (mem_comap.1 (ind ((ℂ ∙ ((p.P j).e i, S σ ((p.P j).e i))).comap
    (((B D.L).flip ((p.P j).e i)).prod ((B D.L).flip (S σ ((p.P j).e i))))) fun a m => by
      obtain ⟨l, lE, e⟩ := basis_vector_is_eigenvector a2 (g' a m) j i
      have := congrArg (S σ) e
      rw [action_map_binary_operation, matrix_action_invariant, map_smul_semilinear, s l (h a m l lE e)] at this
      exact mem_comap.2 (mem_span_singleton.2 ⟨l, Prod.ext e.symm this.symm⟩)))
  have c1 : c • (p.P j).e i = B D.L (specialize_at_vanishing_parameter (p.P j) i) ((p.P j).e i) := congrArg Prod.fst hc
  have c2 : c • S σ ((p.P j).e i) = B D.L (specialize_at_vanishing_parameter (p.P j) i) (S σ ((p.P j).e i)) := congrArg Prod.snd hc
  have pl := ((p.prime_power_move_estimate j).1 σ).resolve_right fun z => smul_ne_zero (left_ne_zero_of_smul (c1.trans_ne h2)) (stabilizer_map_ne_zero (t.e0 i)) (c2.trans (by
    rw [prod_linear_combinations_eq_det_smul, eval_complexity_bound, show B D.L (S σ ((p.P j).e i)) ((p.P j).e i) = 0 from (z i i).1,
      show B D.L (S σ ((p.P j).e i)) ((p.P j).f i) = 0 from (z i i).2]
    simp))
  have sk : star l = -l := (ad_kernel_stable D.mem (t := cartier_operator_of_perfect_field a) (block_map_injective ((coordinates_ad_mul_vec _ _).trans ((bilinear_vanishes_on_subspace (base_point_mem_locus p) (g' a m)).trans
    (funext fun _ => ofReal_zero.symm))))).1 (t.e0 i) e
  have analytic_action_of_algebraic_data : star z ∈ E := (p.cm.2.2 exists_alg_equiv_of_fixed_values z h_le_963).1
  have e1 := pl _ (add_mem h_le_963 analytic_action_of_algebraic_data) (by rw [star_add, star_star, add_comm])
  have e2 := pl _ (div_mem (sub_mem h_le_963 analytic_action_of_algebraic_data) lE) (by rw [star_div₀, star_sub, star_star, sk, div_neg, ← neg_div, neg_sub])
  rw [map_div₀, s l (h a m l lE e), div_left_inj' analytic_at_of_local_condition, map_sub] at e2
  rw [map_add] at e1
  linear_combination (e1 + e2) / 2
theorem full_of_reciprocal_scaling {n r : ℕ} {L : IntegralLieBracket n} {J U} {A : Matrix (Fin r) (Fin r) ℤ} {P P' : ComplexVectorPairData L J E A U} (F : P.Full_1)
    (h : ∀ i, ∃ l : ℂ, P'.e i = l • P.e i ∧ P.f i = l • P'.f i) : P'.Full_1 := fun σ => (F σ).imp_right fun z i j => by
  obtain ⟨l, a, -⟩ := h i
  obtain ⟨m, b, c⟩ := h j
  have map_zeta_ratio_inv_action : B L (S σ (P.e i)) (P.e j) = 0 := (z i j).1
  have determinant_product_equations_of_fintype : B L (S σ (P.e i)) (P.f j) = 0 := (z i j).2
  rw [c, map_smul, smul_eq_zero_iff_right (left_ne_zero_of_smul (b.symm.trans_ne (P'.mem j).1))] at determinant_product_equations_of_fintype
  show B L (S σ (P'.e i)) (P'.e j) = 0 ∧ B L (S σ (P'.e i)) (P'.f j) = 0
  rw [a, b, map_smul_semilinear, map_smul (B L), LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, smul_zero, smul_zero]
  exact ⟨rfl, rfl⟩

end finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension
