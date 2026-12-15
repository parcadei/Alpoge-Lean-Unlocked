import P.LiftUnique_M13043

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.constraint_indicator_product
open SiegelGeometry.scalar_extension_condition_1 MvPolynomial Filter Topology
open SiegelGeometry.weighted_degree_sequence_condition.Int_100

variable {σ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem fraction_field_image_eval (h : AlgebraicIndependent ℚ T) : scalar_extension_condition_1.IsFractionFieldImage (matrix_submodule T) (rational_polynomial_eval T) :=
  fraction_field_image_of_mem_closure h (rational_eval_mem _ (mem_matrix_submodule T) fun q => SubfieldClass.ratCast_mem _ q)
    fun i => Subfield.subset_closure ⟨X i, rational_polynomial_eval_var i⟩
theorem val_rat_cast {F : Type} [Field F] [CharZero F] (φ : divisor_section_space_1 T →+* F) (q : ℚ) : val φ (q : L) = q := by
  have := val_rational_polynomial_eval φ (C q)
  rwa [rational_polynomial_eval_const, rational_polynomial_eval_const] at this
def exists_ring_maps_with_nilpotent_images {F : Type} [Field F] (φ : divisor_section_space_1 T →+* F) (g : L ≃ₐ[matrix_submodule T] L) : divisor_section_space_1 T →+* F :=
  φ.comp ((g : L →+* L).restrict (divisor_section_space_1 T) (divisor_section_space_1 T) fun _ hx => map_mem_divisor_section_space _ (alg_equiv_fix_generator g) hx)
theorem eval_rename_map_eq {F : Type} [Field F] (φ : divisor_section_space_1 T →+* F) (g : L ≃ₐ[matrix_submodule T] L) {a : L} (h : a ∈ divisor_section_space_1 T) :
    val (exists_ring_maps_with_nilpotent_images φ g) a = val φ (g a) := by
  rw [val_of_cross_mul _ h, val_of_cross_mul _ (show g a ∈ divisor_section_space_1 T from map_mem_divisor_section_space (g : L →+* L) (alg_equiv_fix_generator g) h)]; rfl

theorem exists_extension_of_basis_agreement (h0 : scalar_extension_condition_1.integral_differential_tensor_lattice) [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {κ : Type} [Fintype κ]
    {ξ : κ → L} (hξ : ∀ k, ξ k ∈ divisor_section_space_1 T) (φ₀ φ₁ : divisor_section_space_1 T →+* ℂ) (h : ∀ i, val φ₁ (T i) = val φ₀ (T i)) :
    ∃ g : L ≃ₐ[matrix_submodule T] L, ∀ k, val φ₁ (g (ξ k)) = val φ₀ (ξ k) := by
  classical
  have := hT.isAlgebraic_field
  have := normal_extension (K := matrix_submodule T) (L := L)
  let E := IntermediateField.adjoin (matrix_submodule T) (Set.range ξ)
  have : FiniteDimensional (matrix_submodule T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let x : κ → E := fun k => ⟨ξ k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
  let p : (E →ₐ[matrix_submodule T] L) → Subspace ℚ (κ → ℚ) := fun ι =>
    LinearMap.ker (Fintype.linearCombination ℚ fun k => val φ₁ (ι (x k)) - val φ₀ (ξ k))
  have abs_sum_le_of_forall_le : ∀ (φ : divisor_section_space_1 T →+* ℂ) (c : κ → ℚ) (y : κ → L), (∀ k, y k ∈ divisor_section_space_1 T) →
      val φ (∑ k, (c k : L) * y k) = ∑ k, c k • val φ (y k) := fun φ c y hy => by
    rw [place_val_linear_combination φ _ fun k _ => mul_mem (rat_cast_mem T _) (hy k)]
    exact Finset.sum_congr rfl fun k _ => by rw [residue_congr_mul φ (rat_cast_mem T _) (hy k), val_rat_cast, Rat.smul_def]
  obtain ⟨ι, hι⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p) (Set.eq_univ_of_forall fun c => by
    set u := ∑ k, (c k : L) * ξ k with hu
    have eval_det_mul_det_mem : u ∈ divisor_section_space_1 T := sum_mem fun k _ => mul_mem (rat_cast_mem T _) (hξ k)
    let P := (minpoly (matrix_submodule T) u).map (algebraMap (matrix_submodule T) L)
    have isa_101 : ∀ i, P.coeff i ∈ divisor_section_space_1 T := fun i => by
      rw [Polynomial.coeff_map]; exact etale_eval_mem_minimal_prime (divisor_section_space_1 T) (fun g => map_mem_divisor_section_space (g : L →+* L) (alg_equiv_fix_generator g) eval_det_mul_det_mem) i
    have block_matrix_complexity_bound : ∀ i, val φ₁ (P.coeff i) = val φ₀ (P.coeff i) := fun i => by
      have := isa_101 i
      rw [Polynomial.coeff_map] at this ⊢
      obtain ⟨f, hf⟩ := (fraction_field_image_eval hT.1).mem_of_integral_over_adjoin (mem_section_space_iff_integral.1 this)
      rw [← hf, val_rational_polynomial_eval, val_rational_polynomial_eval, funext h]
    obtain ⟨a, -, bounded_relation_complexity_of_section_coordinate, va⟩ := (h0 σ L T hT ℂ).2 φ₁ P (val φ₀ u)
      ((minpoly.monic (Algebra.IsIntegral.isIntegral u)).map _) isa_101 (by
        have e : P.eval u = 0 := by rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
        have := congrArg (val φ₀) e
        rw [Polynomial.eval_eq_sum_range, place_val_linear_combination φ₀ _ fun i _ => mul_mem (isa_101 i) (pow_mem eval_det_mul_det_mem i), place_val_zero] at this
        rw [← this]
        exact Finset.sum_congr rfl fun i _ => by rw [block_matrix_complexity_bound, residue_congr_mul φ₀ (isa_101 i) (pow_mem eval_det_mul_det_mem i), valuation_bound_of_curve_expansion φ₀ eval_det_mul_det_mem])
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (R := matrix_submodule T) u)
      (x := a) (by rwa [Polynomial.eval_map_algebraMap] at bounded_relation_complexity_of_section_coordinate)
    refine Set.mem_iUnion.2 ⟨scalar_extension_condition_1.derivation_residue_set E g, ?_⟩
    have e : g u = ∑ k, (c k : L) * g (ξ k) := by simp [hu]
    rw [e, abs_sum_le_of_forall_le φ₁ c (fun k => g (ξ k)) fun k => map_mem_divisor_section_space (g : L →+* L) (alg_equiv_fix_generator g) (hξ k), hu, abs_sum_le_of_forall_le φ₀ c _ hξ, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at va
    simp only [← smul_sub] at va
    exact va)
  obtain ⟨g, hg⟩ := exists_automorphism_extending_embedding E ι
  refine ⟨g, fun k => ?_⟩
  have : (Pi.single k 1 : κ → ℚ) ∈ p ι := hι ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply_single, one_smul, sub_eq_zero, ← hg] at this
  exact this

theorem continuous_rational_polynomial_eval (f : MvPolynomial σ ℚ) : Continuous fun w : σ → ℂ => rational_polynomial_eval w f := by
  induction f using MvPolynomial.induction_on with
  | C q => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, rational_polynomial_eval_var]; exact hp.mul (continuous_apply i)
theorem norm_root_le_of_coeff_bound_1 {p : Polynomial ℂ} (hp : p.Monic) {x : ℂ} (h : p.IsRoot x) :
    ‖x‖ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ + 1 := by
  have := (h.norm_lt_cauchyBound hp.ne_zero).le
  rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one] at this
  have b : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊) (fun _ _ => zero_le) hi
  simpa using NNReal.coe_le_coe.2 (this.trans (add_le_add_left b 1))

theorem exists_finite_valuation_neighborhood (h0 : scalar_extension_condition_1.integral_differential_tensor_lattice) : intermediate_field_valuation_bound_7 := by
  intro σ κ _ _ L _ _ _ T hT ξ φ₀ hξ W hW
  choose φ hφ using (h0 σ L T hT ℂ).1
  refine Filter.mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
  have norm_sq_mul_pow_le_sum_of_squares : ∀ a : divisor_section_space_1 T, ∃ x, Tendsto (fun w => φ w a) 𝒰 (𝓝 x) := fun a => by
    obtain ⟨p, hp, e⟩ := mem_section_space_iff_integral.1 a.2
    have c : Continuous fun w : σ → ℂ => ∑ i ∈ Finset.range p.natDegree, ‖rational_polynomial_eval w (p.coeff i)‖ + 1 :=
      (continuous_finsetSum _ fun i _ => (continuous_rational_polynomial_eval _).norm).add continuous_const
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) (∑ i ∈ Finset.range p.natDegree,
      ‖rational_polynomial_eval (fun i => val φ₀ (T i)) (p.coeff i)‖ + 1 + 1)).ultrafilter_le_nhds (𝒰.map fun w => φ w a)
      (le_principal_iff.2 ((((c.tendsto _).eventually_lt_const (lt_add_one _)).filter_mono h𝒰).mono fun w hw => by
        have r := eval_eq_zero_of_specialization (φ w) a.2 e
        rw [funext (hφ w), val_eq_hom, ← Polynomial.eval_map] at r
        have := norm_root_le_of_coeff_bound_1 (hp.map _) r
        simp only [hp.natDegree_map, Polynomial.coeff_map] at this
        exact mem_closedBall_zero_iff.2 (this.trans hw.le)))
    exact ⟨x, hx⟩
  choose f hf using norm_sq_mul_pow_le_sum_of_squares
  let φ₁ : divisor_section_space_1 T →+* ℂ :=
    { toFun := f
      map_one' := tendsto_nhds_unique (hf 1) (by simpa using tendsto_const_nhds)
      map_zero' := tendsto_nhds_unique (hf 0) (by simpa using tendsto_const_nhds)
      map_mul' := fun a b => tendsto_nhds_unique (hf (a * b)) (by simpa using (hf a).mul (hf b))
      map_add' := fun a b => tendsto_nhds_unique (hf (a + b)) (by simpa using (hf a).add (hf b)) }
  have lim : ∀ a ∈ divisor_section_space_1 T, Tendsto (fun w => val (φ w) a) 𝒰 (𝓝 (val φ₁ a)) := fun a ha => by
    simp only [val_of_cross_mul _ ha]; exact hf _
  obtain ⟨g, hg⟩ := exists_extension_of_basis_agreement h0 hT hξ φ₀ φ₁ fun i => tendsto_nhds_unique (lim _ (coordinate_mem_generated T i)) (by
    simp only [hφ]; exact ((continuous_apply i).tendsto _).mono_left h𝒰)
  have : Tendsto (fun w k => val (exists_ring_maps_with_nilpotent_images (φ w) g) (ξ k)) 𝒰 (𝓝 fun k => val φ₀ (ξ k)) := tendsto_pi_nhds.2 fun k => by
    simp only [eval_rename_map_eq _ g (hξ k), ← hg]
    exact lim _ (map_mem_divisor_section_space (g : L →+* L) (alg_equiv_fix_generator g) (hξ k))
  exact mem_of_superset (this hW) fun w hw => ⟨_, fun i => by rw [eval_rename_map_eq _ g (coordinate_mem_generated T i), alg_equiv_fix_generator, hφ], hw⟩

end SiegelGeometry.weighted_degree_sequence_condition.constraint_indicator_product
