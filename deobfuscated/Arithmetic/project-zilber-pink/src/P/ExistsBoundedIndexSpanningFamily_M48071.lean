import P.IsIntegralOfPrimeLocalTests_M51011
import P.SiegelZilberPinkHeightBound_M91952

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.valuative_approximation
open Matrix NumberField Finset
open Module (finrank)
open L (SurjectiveParabolicLieEndomorphism affine_map_intertwines scaled_mul_mem_filtration_transpose ad_complexification ad_neg_2)
open E (Equ_100)
open polynomial_differentiation_condition_1 (com_124)

theorem characters_agree_on_sup {E F : Equ_100} {σ τ : ℂ ≃+* ℂ} (a : characters_agree_on_domain E σ τ) (b : characters_agree_on_domain F σ τ) : characters_agree_on_domain (E ⊔ F) σ τ := fun _ m =>
  sup_le (c := (RingHom.eqLocusField σ.toRingHom τ.toRingHom).toIntermediateField fun q => by
    show σ (algebraMap ℚ ℂ q) = τ (algebraMap ℚ ℂ q); simp) a b m
theorem algebraic_adjoin_of_dimension_gap (F : Equ_100) [FiniteDimensional ℚ F] (φ : F →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ y : F, σ y = φ y :=
  (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
theorem lie_102 (E F : Equ_100) [NumberField E] [NumberField ↥(E ⊔ F)] {c : ℕ} (hE : finrank ℚ E ≤ c) (hF : 20 * c ^ 6 ≤ finrank ℚ F)
    (s : Finset (ℂ ≃+* ℂ)) (hs : s.card ≤ c) (f : ℂ → ℝ) (pair_eq_code_of_equality : ∀ z, 0 ≤ f z) (ξ : ↥(E ⊔ F)) {A ρ : ℝ} (A1 : 1 ≤ A) (family_projection_1 : 0 ≤ ρ)
    (h_cont_107 : ρ ^ c ^ 3 ≤ A⁻¹) (h : ∀ σ : ℂ ≃+* ℂ, f (σ ξ) ≤ A ^ 8 ∧ ((¬ ∃ τ ∈ s, characters_agree_on_domain F σ τ) → f (σ ξ) ≤ 1 ∧
      (characters_agree_on_domain E σ (.refl ℂ) → f (σ ξ) ≤ ρ))) : ∏ φ : ↥(E ⊔ F) →+* ℂ, f (φ ξ) ≤ A⁻¹ := by
  classical
  choose e he using algebraic_adjoin_of_dimension_gap (E ⊔ F)
  choose u hu using algebraic_adjoin_of_dimension_gap E
  let res := fun φ : ↥(E ⊔ F) →+* ℂ => φ.comp (IntermediateField.inclusion (le_sup_left : E ≤ E ⊔ F)).toRingHom
  have re : ∀ φ z (m : z ∈ E), e φ z = res φ ⟨z, m⟩ := fun φ z m => he φ ⟨z, le_sup_left (a := E) m⟩
  obtain ⟨reduction_of_canonical_height_hypotheses, hb⟩ : ∃ t : Finset _, ∀ φ, φ ∈ t ↔ ∃ τ ∈ s, characters_agree_on_domain F (e φ) τ := ⟨univ.filter _, fun _ => mem_filter_univ _⟩
  obtain ⟨fix, hx⟩ : ∃ t : Finset _, ∀ φ, φ ∈ t ↔ characters_agree_on_domain E (e φ) (.refl ℂ) := ⟨univ.filter _, fun _ => mem_filter_univ _⟩
  have block_matrix_complexity_bound : (univ : Finset (E →+* ℂ)).card ≤ c := (Embeddings.card E ℂ).trans_le hE
  have c1 : 1 ≤ c := Module.finrank_pos.trans_le hE
  have h1 : reduction_of_canonical_height_hypotheses.card ≤ c * c := by
    refine (card_le_card (t := s.biUnion fun τ => univ.filter fun φ => characters_agree_on_domain F (e φ) τ) fun φ m => by simpa using (hb φ).1 m).trans
      ((card_biUnion_le_card_mul _ _ c fun τ _ => (card_le_card_of_injOn res (fun _ _ => mem_univ _) fun φ a ψ b w =>
        RingHom.ext fun z => ?_).trans block_matrix_complexity_bound).trans (by gcongr))
    rw [← he, ← he]
    exact characters_agree_on_sup (fun z m => by rw [re φ z m, re ψ z m, w])
      (fun z m => ((mem_filter.1 a).2 z m).trans ((mem_filter.1 b).2 z m).symm) z z.2
  have h2 : 20 * c ^ 6 ≤ c * fix.card := by
    refine hF.trans ((IntermediateField.finrank_le_of_le_right (le_sup_right : F ≤ E ⊔ F)).trans ((Embeddings.card _ ℂ).ge.trans
      ((card_le_card_of_injOn (t := univ ×ˢ fix) (fun φ => (res φ, (u (res φ)).symm.toRingHom.comp φ)) (fun φ _ => ?_)
        fun φ _ ψ _ w => ?_).trans (by rw [card_product]; gcongr))))
    · exact mem_product.2 ⟨mem_univ _, (hx _).2 fun z m => (re _ z m).trans
        ((u (res φ)).symm_apply_eq.2 (hu (res φ) ⟨z, m⟩).symm)⟩
    · obtain ⟨a, b⟩ := Prod.mk.inj w
      rw [a] at b
      exact RingHom.ext fun z => (u (res ψ)).symm.injective (RingHom.congr_fun b z)
  have h3 : c ^ 3 * (8 * reduction_of_canonical_height_hypotheses.card + 1) ≤ (fix \ reduction_of_canonical_height_hypotheses).card := by
    have := le_card_sdiff reduction_of_canonical_height_hypotheses fix
    have : 20 * c ^ 5 ≤ fix.card := Nat.le_of_mul_le_mul_left (le_of_eq_of_le (by ring) h2) c1
    have : c ^ 3 * (8 * reduction_of_canonical_height_hypotheses.card + 1) ≤ 8 * c ^ 5 + c ^ 3 := le_of_le_of_eq (b := c ^ 3 * (8 * (c * c) + 1)) (by gcongr) (by ring)
    have : c ^ 3 ≤ c ^ 5 := pow_le_pow_right₀ c1 (by norm_num)
    have : c * c ≤ c ^ 5 := (pow_two c).ge.trans (pow_le_pow_right₀ c1 (by norm_num))
    omega
  have h_loc_7310 : ρ ≤ 1 := (pow_le_one_iff_of_nonneg family_projection_1 (by positivity)).1 (h_cont_107.trans (inv_le_one_of_one_le₀ A1))
  calc _ ≤ ∏ φ, (if φ ∈ reduction_of_canonical_height_hypotheses then A ^ 8 else 1) * (if φ ∈ fix \ reduction_of_canonical_height_hypotheses then ρ else 1) := prod_le_prod₀ (fun _ _ => pair_eq_code_of_equality _) fun φ _ => by
        obtain ⟨a, b⟩ := h (e φ)
        rw [he] at a b
        rw [← hb, ← hx] at b
        by_cases w : φ ∈ reduction_of_canonical_height_hypotheses
        · simpa [w] using a
        · by_cases w' : φ ∈ fix
          exacts [by simpa [w, w'] using (b w).2 w', by simpa [w, w'] using (b w).1]
    _ = (A ^ 8) ^ reduction_of_canonical_height_hypotheses.card * ρ ^ (fix \ reduction_of_canonical_height_hypotheses).card := by simp only [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]
    _ ≤ (A ^ 8) ^ reduction_of_canonical_height_hypotheses.card * A⁻¹ ^ (8 * reduction_of_canonical_height_hypotheses.card + 1) := mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one family_projection_1 h_loc_7310 h3).trans
        ((pow_mul _ _ _).trans_le (pow_le_pow_left₀ (by positivity) h_cont_107 _))) (by positivity)
    _ = A⁻¹ := by rw [pow_succ A⁻¹, ← pow_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul]

section
variable {n m : ℕ} {L : IntegralLieBracket n} {L₁ : IntegralLieBracket m} {ι κ μ : Type} {F : Equ_100}
theorem affine_intertwiner_map (x : complex_coordinate_condition n ℝ) : affine_map_intertwines L (block_mem_lie_algebra_iff x) = (affine_map_intertwines L x).map (↑) := by
  show _ = Complex.ofRealHom.mapMatrix _
  rw [affine_map_intertwines, affine_map_intertwines, two_smul, two_smul, ad_complexification]
  simp only [map_add, map_one, map_pow]; rfl
theorem exi_200 {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} {ε π : transform_compatible n ℂ} (p : LieBracketRetractConditions L L₁ J J' ε) (h_loc_3649 : Jᴴ = Jᵀ)
    (h_arg_5470 : J'ᴴ = J'ᵀ) {x : complex_coordinate_condition n ℂ} {x₁ : complex_coordinate_condition m ℂ} (e : J' *ᵥ x₁ = ε *ᵥ x) (i : π * ε * π = π * ε ∨ π * ε * π = ε * π)
    (k : πᴴ * scaled_mul_mem_filtration L ℂ = scaled_mul_mem_filtration L ℂ * π) (t : affine_map_intertwines L x * π = π ∨ affine_map_intertwines L x * π = -π) (a : transform_compatible m ℂ) (h : a = J * π * J') :
    a * a = a ∧ aᴴ * scaled_mul_mem_filtration L₁ ℂ = scaled_mul_mem_filtration L₁ ℂ * a ∧ (affine_map_intertwines L₁ x₁ * a = a ∨ affine_map_intertwines L₁ x₁ * a = -a) := by
  subst h
  have u : ad L₁ ℂ x₁ * J = J * ad L ℂ x := by rw [← p.ad_map_eq_conjugate, e, transport_operator_add p.e, ← Matrix.mul_assoc, p.b]
  have w : affine_map_intertwines L₁ x₁ * (J * π * J') = J * (affine_map_intertwines L x * π) * J' := by
    simp only [affine_map_intertwines, pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← u]
    simp only [Matrix.mul_assoc, ← u]
  have k' := congrArg transpose p.scaled_mul_mem_filtration
  simp only [transpose_mul, transpose_transpose, scaled_mul_mem_filtration_transpose] at k'
  refine ⟨?_, ?_, t.imp (fun t => by rw [w, t]) fun t => by rw [w, t, Matrix.mul_neg, Matrix.neg_mul]⟩
  · rw [show J * π * J' * (J * π * J') = J * (π * (J' * J) * π) * J' by simp only [Matrix.mul_assoc], p.a]
    obtain i | i := i <;> rw [i]
    exacts [by simp only [Matrix.mul_assoc, p.c], by simp only [← Matrix.mul_assoc, p.b]]
  · rw [conjTranspose_mul, conjTranspose_mul, h_loc_3649, h_arg_5470, Matrix.mul_assoc, Matrix.mul_assoc, p.scaled_mul_mem_filtration, ← Matrix.mul_assoc _ _ J', k]
    simp only [← Matrix.mul_assoc, k']
theorem matrix_condition_mul_3 [Fintype κ] {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ} (a : matrix_defined_over_coordinates F A) (b : matrix_defined_over_coordinates F B) : matrix_defined_over_coordinates F (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (a i k) (b k j)
theorem complexify_rat_defined_over (A : Matrix ι κ ℚ) : matrix_defined_over_coordinates F (com_124 A) := fun _ _ => SubfieldClass.ratCast_mem F _
theorem defined_over_one_sub_sum [Fintype ι] {π : ι → transform_compatible n ℂ} (a : ∀ i, matrix_defined_over_coordinates F (π i)) : matrix_defined_over_coordinates F (1 - ∑ i, π i) := fun i j =>
  sub_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (by rw [Matrix.sum_apply]; exact sum_mem fun k _ => a k i j)
theorem conj_transpose_map_eq_transpose (t : PeriodUniformization F) {A : Matrix ι κ ℂ} (a : matrix_defined_over_coordinates F A) (σ : ℂ ≃+* ℂ) : (A.map σ)ᴴ = (A.map σ)ᵀ :=
  Matrix.ext fun i j => (t.2 _ (t.2 _ (a j i) σ).1 σ).2
theorem root_coordinate_mem {U : RootCorootAxioms n} {x : complex_coordinate_condition n ℝ} (a : x ∈ derivation_residue_set U) : block_mem_lie_algebra_iff x ∈ exists_uniform_bound_of_small_sq_integral U :=
  L.mem_cell_iff_scaled_bounds.2 fun φ => L.mem_real_span_of_rational_duals.1 a (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap)
end

section
variable {D D' : IsHypersurfacePresentation} {i : GeneratedFunctionAlgebra D D'} {c q c₁ C C' q₁ : ℕ} {s : AbelianUniformizationData_1 i c q} {τ : LocalModelCompatibility s} (κ : IntegralHypersurfaceExtension τ c₁ C C' q₁)
def hermitian_pairing_eq_twice_norm_sq (j : Fin s.R'.m) (g : growth_subalgebra κ.D₁.n) : ℂ :=
  (s.R'.π j * κ.b.J' * com_124 g.1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' * com_124 g⁻¹.1 * κ.b.J).trace
theorem coordinate_vector_embedding_action (σ : ℂ ≃+* ℂ) : κ.b.J'.map σ *ᵥ block_mem_lie_algebra_iff κ.x' = s.ε.map σ *ᵥ block_mem_lie_algebra_iff i.x' := by
  have : κ.b.J' * finite_type_countable_fibre_relations ℂ κ.b.ι = s.ε := by
    have := congrArg (κ.b.J' * ·) κ.b.sec_103.2.2.2.1
    simpa only [← Matrix.mul_assoc, κ.b.sec_103.1, κ.b.sec_103.2.2.1] using this
  rw [← congrArg (·.map σ) this, valuation_matrix_mul, ← mulVec_mulVec, IntegralHypersurfaceExtension.x', W.aeval_eq_zero_iff_of_prime_relation, L.complexify_mul_vec_1]
  congr 2
  exact Matrix.ext fun a b => by simp [finite_type_countable_fibre_relations]
theorem embedding_norm_bound_of_galois_bounds (analytic_at_orbit_coordinates : polynomial_atlas_prime_condition) (g : growth_subalgebra κ.D₁.n) (hg : SurjectiveParabolicLieEndomorphism κ.D₁.L g.1) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) : ‖σ (hermitian_pairing_eq_twice_norm_sq κ j g)‖ ≤ power_series_lift_of_generators κ.D₁ κ.x' g ∧
    (σ (hermitian_pairing_eq_twice_norm_sq κ j g) = 0 → κ.b.J.map σ * (s.R'.π j).map σ * κ.b.J'.map σ * com_124 g.1 *
      (κ.b.J.map σ * (1 - ∑ j, s.R'.π j) * κ.b.J'.map σ) = 0) := by
  have definable_coordinate_bounds := s.definable_coordinate_bounds.2.1
  have jp := (lie_bracket_retract_conditions κ.b s.mul_ad_eq_zero_of_weights.1.fa.2.2.1).map σ
  obtain ⟨k, e⟩ := (definable_coordinate_bounds.pr j).2.2.2.2.2 σ
  have hx := root_coordinate_mem definable_coordinate_bounds.pt.1.2.2
  have transfer_of_algebraic_independent_images : ∀ k, (s.R'.π k)ᴴ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * s.R'.π k := fun k => by
    rw [← transpose_intertwines_killing_form, ← (definable_coordinate_bounds.pr k).2.2.2.2.1]; rfl
  have T := fun π => exi_200 (π := π) jp (conj_transpose_map_eq_transpose s.fl.1 κ.b.rat.1 σ) (conj_transpose_map_eq_transpose s.fl.1 κ.b.rat.2.1 σ) (coordinate_vector_embedding_action κ σ)
  have := analytic_at_orbit_coordinates κ.D₁ g (κ.b.J.map σ * s.R'.π k * κ.b.J'.map σ) (κ.b.J.map σ * (1 - ∑ j, s.R'.π j) * κ.b.J'.map σ) _ κ.x'
    (κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1.2.2.2.1 _ definable_coordinate_bounds.pt.1.1) hg (affine_intertwiner_map _) fun a m => (List.mem_pair.1 m).elim
    (T _ (.inl (projector_mul_projector_eq s.R' k jp.e)) (transfer_of_algebraic_independent_images k) ?_ a) (T _ (.inr (matrix_ext_of_eval_eq fun y => ?_)) ?_ (.inl (matrix_ext_of_eval_eq fun y => ?_)) a)
  · rw [hermitian_pairing_eq_twice_norm_sq, trace_mul_comm, is_integral_trace]
    simpa only [valuation_matrix_mul, complexify_map_aut, map_projector_complement σ definable_coordinate_bounds, e, Matrix.mul_assoc] using this
  · obtain ⟨β, w⟩ : ∃ β : ℂ, affine_map_intertwines D.L (block_mem_lie_algebra_iff i.x') * s.R'.π k = β • s.R'.π k := ⟨1 + 2 * (s.R'.α k (block_mem_lie_algebra_iff i.x') * s.R'.α k (block_mem_lie_algebra_iff i.x')), by
      rw [affine_map_intertwines, pow_two, add_mul, one_mul, smul_mul_assoc, mul_assoc, ad_mul_vec_eq_sum_root_projections s.R' k hx, mul_smul_comm, ad_mul_vec_eq_sum_root_projections s.R' k hx, add_smul,
        one_smul, mul_smul, mul_smul]⟩
    have := congrArg (HMul.hMul (affine_map_intertwines D.L (block_mem_lie_algebra_iff i.x'))) w
    rw [← mul_assoc, L.intertwiner_mul_self (L.ad_cube_eq_neg (connectedComponentIn_subset _ _ definable_coordinate_bounds.pt.1.1)), one_mul, mul_smul_comm, w] at this
    have : ((β - 1) * (β + 1)) • s.R'.π k = 0 := by
      rw [show (β - 1) * (β + 1) = β * β - 1 by ring, sub_smul, mul_smul, ← this, one_smul, sub_self]
    rw [w]
    obtain z | z := smul_eq_zero.1 this
    · exact (mul_eq_zero.1 z).imp (fun z => by rw [sub_eq_zero.1 z, one_smul]) fun z => by
        rw [eq_neg_of_add_eq_zero_left z, neg_smul, one_smul]
    · exact .inl (by rw [z, smul_zero])
  · simp only [← mulVec_mulVec]
    exact complement_mul_vec s.R' (mem_of_pairing_eq_zero s.R' jp.e (complement_projection_mem s.R' y))
  · rw [conjTranspose_sub, conjTranspose_one, conjTranspose_sum, sub_mul, mul_sub, sum_mul, mul_sum, one_mul, mul_one]
    simp only [transfer_of_algebraic_independent_images]
  · rw [← mulVec_mulVec, affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec _ (ad _ _ _),
      (s.R'.isolate_weight_component _ hx).1 _ (complement_projection_mem s.R' y), mulVec_zero, smul_zero, add_zero]
theorem padic_norm_level_eq (τ : LocalModelCompatibility s) (l : IntegralFieldRealization) : ‖(τ.N : ℚ_[l])‖ = if l ∈ τ.𝓛 then ((l.1 : ℝ) ^ τ.a l)⁻¹ else 1 := by
  rw [LocalModelCompatibility.N, Nat.cast_prod, norm_prod, ← prod_ite_eq' τ.𝓛 l fun l' => ((l.1 : ℝ) ^ τ.a l')⁻¹]
  refine prod_congr rfl fun l' _ => ?_
  rw [isi_100 l (pow_pos l'.2.pos _), l'.2.factorization_pow, Finsupp.single_apply]
  by_cases e : l' = l
  · rw [if_pos e, if_pos (show l'.1 = l.1 from e ▸ rfl)]
  · rw [if_neg e, if_neg fun z => e (Subtype.ext z), pow_zero, inv_one]
theorem eventually_transfer_to_alg_closed_fields (quadratic_form_eq_neg_trace : differential_regularity) (τ : LocalModelCompatibility s) {A : transform_compatible D.n ℂ} (hA : matrix_defined_over_coordinates i.F A) (h : ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
    s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0) (j : Fin s.R'.m) (hj : ad D.L ℂ (s.R'.z j) * i.e ≠ 0) :
    s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0 := by
  have definable_coordinate_bounds := s.definable_coordinate_bounds.2.1
  obtain ⟨w₁, w₂, w₃, w₄⟩ := τ.sum_vanishes_iff_on_uniqueness_sets.w
  have exists_alg_equiv_of_fixed_values : ∀ σ, characters_agree_on_domain i.F σ (.refl ℂ) → ∀ j k, (s.R'.π k).map σ = s.R'.π j → s.R'.π k * A * (1 - ∑ j, s.R'.π j) = 0 →
      s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0 := fun σ a j k e z => by
    rw [← e, ← map_eq_self_of_character_agreement σ hA a, ← map_projector_complement σ definable_coordinate_bounds, ← valuation_matrix_mul, ← valuation_matrix_mul, z]; exact Matrix.map_zero _ (map_zero σ)
  obtain ⟨σ, hσ, w⟩ : ∃ σ, characters_agree_on_domain i.F σ (.refl ℂ) ∧ s.R'.α j (σ ∘ τ.hw) ≠ 0 := by
    by_contra! w
    exact hj (((quadratic_form_eq_neg_trace _ _ D.L D'.L ℂ _ s.R' _ _ _ (L.killing_det_ne_zero D.mem) (L.killing_det_ne_zero D'.mem) s.mul_ad_eq_zero_of_weights.2.2.1 s.mul_ad_eq_zero_of_weights.2.2.2.2.1).2.2.2 j).2.1
      fun a m => Submodule.span_le (p := LinearMap.ker (s.R'.α j)).2 (by rintro _ ⟨σ, p, rfl⟩; exact w σ p)
        (s.hy.2.2.2.2.2.2.2.1 _ w₁ w₂ w₃ (fun z m => let ⟨k, e⟩ := spec w₄ m; ⟨k, by simpa using e⟩) a m))
  obtain ⟨k, e⟩ := (definable_coordinate_bounds.pr j).2.2.2.2.2 σ.symm
  replace e : (s.R'.π k).map σ = s.R'.π j := e ▸ Matrix.ext fun a b => σ.apply_symm_apply _
  refine exists_alg_equiv_of_fixed_values σ hσ j k e ?_
  obtain ⟨m, hm⟩ := exists_int_eq_coordinate s.R' k w₁ w₄
  obtain l | rfl | l := lt_trichotomy m 0
  · refine exists_alg_equiv_of_fixed_values starRingAut (fun z m => (s.fl.1.2 z m (.refl ℂ)).2) k (s.R'.polynomial_family_relation_of_det_bound k) ((definable_coordinate_bounds.pr _).2.2.2.2.1.trans (by rw [derivation_transform_involutive]))
      (h _ (mem_lo_of_mem_wt_of_le (j := m) (by omega) (fixed_or_fixed_iff_ad_eigenvalue.2 ?_)))
    rw [ad_neg_2, neg_mulVec, ((s.R'.isolate_weight_component _ w₁).2 _).1, ((s.R'.isolate_weight_component _ w₁).2 _).2, hm, neg_smul, neg_neg]
  · have := congrArg (·.map σ) (ad_mul_vec_eq_sum_root_projections s.R' k w₁)
    simp only [valuation_matrix_mul, map_matrix_ad, e, ad_mul_vec_eq_sum_root_projections s.R' j (mul_vec_mem_of_span σ w₁), hm, Int.cast_zero, zero_smul, Matrix.map_zero _ (map_zero σ)] at this
    exact absurd ((s.R'.proj_comp_smul_add j).2.1.symm.trans (by rw [(smul_eq_zero.1 this).resolve_left w, zero_mulVec])) (s.R'.proj_comp_smul_add j).1
  · refine h _ (mem_lo_of_mem_wt_of_le (j := -m) (by omega) (fixed_or_fixed_iff_ad_eigenvalue.2 ?_))
    rw [ad_neg_2, neg_mulVec, ((s.R'.isolate_weight_component _ w₁).2 _).1, hm, Int.cast_neg, neg_smul]
end

theorem uniform_bound_self_adjoint_integral_matrix (valuation_condition_of_degree_bounds : kernel_generator_valuation_condition_1) (prime_bound_of_integrality : number_field_subextension_condition) (analytic_at_orbit_coordinates : polynomial_atlas_prime_condition) (intermediate_field_comparison_holds : intermediate_field_comparison_2) (quadratic_form_eq_neg_trace : differential_regularity) : complex_transform_relation := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := prime_bound_of_integrality c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨k, hk⟩ := h₀ C C' hC
  clear h₀
  refine ⟨(k + 11) * (c * c₁), fun D D' i q s τ q₁ κ hf q₂ H a a' ta h_loc_5229 hH hN j hj y hy => ?_⟩
  replace hk := hk D D' i q s τ q₁ κ q₂ a a' ta h_loc_5229
  have definable_coordinate_bounds := s.definable_coordinate_bounds.2.1
  have jp := lie_bracket_retract_conditions κ.b s.mul_ad_eq_zero_of_weights.1.fa.2.2.1
  have := congrArg (· *ᵥ y) (eventually_transfer_to_alg_closed_fields quadratic_form_eq_neg_trace τ (matrix_condition_mul_3 (matrix_condition_mul_3 κ.b.rat.2.1 (complexify_rat_defined_over (a * a'⁻¹).1)) κ.b.rat.1) (fun j hj => ?_) j hj)
  · simpa only [← mulVec_mulVec, complement_mul_vec s.R' hy, zero_mulVec] using this
  have ar := fun σ => embedding_norm_bound_of_galois_bounds κ analytic_at_orbit_coordinates (a * a'⁻¹) (mul_mem ta.1 (inv_mem h_loc_5229.1)).1.1.1 σ j
  by_contra ne
  have x0 : hermitian_pairing_eq_twice_norm_sq κ j (a * a'⁻¹) ≠ 0 := fun z => ne (matrix_ext_of_eval_eq fun y => by
    have e : κ.b.J * s.R'.π j * κ.b.J' * com_124 (a * a'⁻¹).1 * (κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J') = 0 := (ar (.refl ℂ)).2 z
    have := congrArg (fun X => (s.R'.π j * κ.b.J' * X * κ.b.J) *ᵥ (1 - ∑ j, s.R'.π j) *ᵥ y) e
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ κ.b.J' κ.b.J, jp.a, projector_mul_projector_eq s.R' j jp.e, Matrix.mul_assoc _ s.ε κ.b.J', jp.c,
      Matrix.mul_zero, Matrix.zero_mul, zero_mulVec] at this ⊢
    rwa [← mulVec_mulVec, ← mulVec_mulVec, complement_mul_vec s.R' (mem_of_pairing_eq_zero s.R' jp.e (complement_projection_mem s.R' y)), mulVec_mulVec, Matrix.mul_assoc, jp.b,
      mulVec_mulVec] at this)
  have q0 := κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1
  have p0 := ta.2.1
  have := s.definable_coordinate_bounds.1.pt.2.2.1
  have := definable_coordinate_bounds.pt.2.2.1
  have := s.fl.1.1
  have : NumberField ↥(s.L ⊔ s.L') := {}
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have h_loc_9459 : ∀ j, matrix_defined_over_coordinates (s.L ⊔ s.L' ⊔ i.F) (s.R'.π j) := fun j p r =>
    le_sup_left (a := s.L ⊔ s.L') (le_sup_right (a := s.L) ((definable_coordinate_bounds.pr j).2.2.1 p r))
  have h_mem_952 : matrix_defined_over_coordinates (s.L ⊔ s.L' ⊔ i.F) κ.b.J := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 p r)
  have h_mem_1933 : matrix_defined_over_coordinates (s.L ⊔ s.L' ⊔ i.F) κ.b.J' := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 p r)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ↥(s.L ⊔ s.L' ⊔ i.F), ξ.1 = hermitian_pairing_eq_twice_norm_sq κ j (a * a'⁻¹) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := ⟨⟨_, sum_mem fun p _ =>
    matrix_condition_mul_3 (matrix_condition_mul_3 (matrix_condition_mul_3 (matrix_condition_mul_3 (matrix_condition_mul_3 (matrix_condition_mul_3 (matrix_condition_mul_3 (h_loc_9459 j) h_mem_1933) (complexify_rat_defined_over _)) h_mem_952) (defined_over_one_sub_sum h_loc_9459)) h_mem_1933) (complexify_rat_defined_over _)) h_mem_952 p p⟩ *
      q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4), by push_cast; rfl⟩
  have h_loc_2624 : ∀ σ : ℂ ≃+* ℂ, σ ξ = σ (hermitian_pairing_eq_twice_norm_sq κ j (a * a'⁻¹)) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := fun σ => by simp [hξ]
  have AnalyticPolynomials_1 : 1 ≤ q₁ + q₂ + H := by omega
  have := intermediate_field_comparison_holds _ ξ τ.N ((q₁ + q₂ + H : ℕ) ^ (k + 11)) (fun z => by
      have := congrArg Subtype.val z
      rw [hξ] at this
      simp [x0, q0.ne', p0.ne'] at this)
    (Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hN)) (fun φ => ?_) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, ?_⟩
  · rw [← pow_mul] at this
    norm_cast at this
    exact hN.not_ge (this.trans (Nat.pow_le_pow_right AnalyticPolynomials_1 (Nat.mul_le_mul_left _
      ((IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul s.definable_coordinate_bounds.2.2 κ.num.2.2.1)))))
  · obtain ⟨σ, e⟩ := algebraic_adjoin_of_dimension_gap _ φ
    have := (ar σ).1.trans hH
    simp only [← e, h_loc_2624, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ ((q₁ + q₂ + H : ℕ) : ℝ) * (q₁ + q₂ + H : ℕ) ^ k * ((q₁ + q₂ + H : ℕ) ^ 6 * (q₁ + q₂ + H : ℕ) ^ 4) := by
          gcongr
          exacts [this.trans (Nat.cast_le.2 (by omega)), by omega, by omega, by omega]
      _ = _ := by ring
  obtain ⟨l, rfl⟩ : ∃ l' : IntegralFieldRealization, l'.1 = l := ⟨⟨l, Fact.out⟩, rfl⟩
  show ∏ φ : _ →+* ℂ, (τ.v l).ν (φ ξ) ≤ _
  have n1 : ∀ N : ℕ, (τ.v l).ν N ≤ 1 := fun N => (valuation_condition_of_degree_bounds 2).2.1 _ _ (isIntegral_natCast N)
  rw [Rat.cast_natCast, padic_norm_level_eq]
  split_ifs with hl
  · obtain ⟨S, hS, cS⟩ := s.fl.2.2.2.2.2.1 l (τ.v l)
    obtain ⟨-, -, -, tendsto_inv_pow_at_top_zero, -, rc, -⟩ := τ.pl l hl
    have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (exists_quartic_decomposition l)
    have c1 : 0 < c := Module.finrank_pos.trans_le s.definable_coordinate_bounds.2.2
    refine lie_102 _ _ s.definable_coordinate_bounds.2.2 hf S hS _ (τ.v l).ν.nonneg ξ A1 (ρ := max (τ.r l) (l.1 ^ τ.a l)⁻¹) (by positivity) ?_ fun σ => ?_
    · obtain e | e := max_choice (τ.r l) (l.1 ^ τ.a l)⁻¹ <;> rw [e]
      exacts [by rwa [← one_div, le_div_iff₀ (by positivity)],
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ A1) (by positivity)]
    have u : (τ.v l).ν (σ ξ) ≤ (τ.v l).ν (σ (hermitian_pairing_eq_twice_norm_sq κ j (a * a'⁻¹)) * q₁ ^ k) := by
      rw [h_loc_2624, map_mul]; exact mul_le_of_le_one_right ((τ.v l).ν.nonneg _) (by exact_mod_cast n1 (q₁ ^ 6 * q₂ ^ 4))
    obtain ⟨u₁, finite_index_system_data⟩ := hk j hj l hl σ
    exact ⟨u.trans (u₁.trans_eq (pow_mul' _ _ _)), fun nb => (finite_index_system_data fun ⟨ρ, p, e⟩ => nb ((cS ρ p).imp fun _ w =>
      ⟨w.1, fun z m => (e z m).trans (w.2 z m)⟩)).imp u.trans fun w e => u.trans (w e)⟩
  · refine prod_le_one₀ (fun _ _ => (τ.v l).ν.nonneg _) fun φ _ => ?_
    obtain ⟨σ, e⟩ := algebraic_adjoin_of_dimension_gap _ φ
    have zero_free_polydisc_iff_ring_bifiltration : ∀ N : ℕ, 0 < N → 0 < (τ.v l).ν N := fun N p => (τ.v l).ν.pos (Nat.cast_ne_zero.2 p.ne')
    have u₁ := zero_free_polydisc_iff_ring_bifiltration _ q0
    have finite_index_system_data := zero_free_polydisc_iff_ring_bifiltration _ p0
    have h_loc_22478 := fun j => separating_coordinates_map σ valuation_condition_of_degree_bounds (τ.v l).toVal (definable_coordinate_bounds.pr j).2.1 κ.num.1 q0
    have upper_half_plane_value_1 := separating_coordinates_map σ valuation_condition_of_degree_bounds (τ.v l).toVal κ.b.rat.2.2.1 dvd_rfl q0
    have h_loc_19784 := separating_coordinates_map σ valuation_condition_of_degree_bounds (τ.v l).toVal κ.b.rat.2.2.2.1 dvd_rfl q0
    have exi_122 := separating_one_sub_sum ((one_le_inv₀ u₁).2 (n1 _)) h_loc_22478
    have G : ∀ a a', κ.PeriodUniformization q₂ a → κ.PeriodUniformization q₂ a' → SeparatingLevelCoordinates (τ.v l).toVal (((τ.v l).ν q₂)⁻¹ * ((τ.v l).ν q₂)⁻¹) (com_124 (a * a'⁻¹).1) :=
      fun a a' p p' => by
        rw [← map_admissible_matrix (τ.v l), map_mul, map_inv, one_le_mul_frobenius_valuation]
        exact separating_coordinates_map_residue _ (((p.2.2 l).1 hl).1.mul ((p'.2.2 l).1 hl).2 (by positivity) (by positivity))
    have := compare_approximate_root_translations ((((((((h_loc_22478 j).mul h_loc_19784 (by positivity) (by positivity)).mul (G a a' ta h_loc_5229) (by positivity) (by positivity)).mul upper_half_plane_value_1
      (by positivity) (by positivity)).mul exi_122 (by positivity) (by positivity)).mul h_loc_19784 (by positivity) (by positivity)).mul
      (G a' a h_loc_5229 ta) (by positivity) (by positivity)).mul upper_half_plane_value_1 (by positivity) (by positivity)) (by positivity)
    rw [← e, h_loc_2624, mul_right_comm, map_mul, map_mul, hermitian_pairing_eq_twice_norm_sq, is_integral_trace, show (a * a'⁻¹)⁻¹ = a' * a⁻¹ by group]
    simp only [valuation_matrix_mul, complexify_map_aut, matrix_action_on_polynomial, matrix_map_one, sum_root_multiplicity_eq_degree, map_mul, map_pow]
    refine mul_le_one₀ ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by field_simp)) (by positivity)
      (pow_le_one₀ u₁.le (n1 _))
end finite_scale_index.finitary_prime_condition.valuative_approximation
