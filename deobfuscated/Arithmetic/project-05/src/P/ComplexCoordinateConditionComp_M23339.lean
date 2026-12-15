import P.ThetaCoefficientNeZero_M18722
import P.DiscreteOfIntegerCoordinates_M94749
import P.FactorialSmulAlternatingExpansion_M27288
import P.HomogeneousRelationOfDenseMultiples_M42173
import P.Value_M51227

namespace NumberFieldEmbeddings_1

open MvPolynomial Height plane_point_data NumberFieldPolynomials_6 Module NumberField

section
variable {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {A M ι σ : Type} [Fintype ι] [Fintype σ]
    [DecidableEq σ] {p : A → ι → ℂ} {t : M → A}
  {x : M → ι → K} {f : σ → ι} {D k : ℕ}

omit [Fintype ι] in
private theorem complex_coordinate_condition_comp (common : complex_coordinate_condition_1 p) {κ : Type} (φ : κ → ι) :
    complex_coordinate_condition_1 fun a => p a ∘ φ := fun τ _ H hH => by
  simpa only [eval_rename] using common τ (fun s => rename φ (H s)) fun s =>
    ⟨(hH s).1.imp fun _ h => h.rename_isHomogeneous, by simpa only [eval_rename] using (hH s).2⟩

omit [Fintype ι] in
private theorem homogeneous_dependence_bound [Finite ι] [Nonempty σ] (common : complex_coordinate_condition_1 p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (dependent : ∀ φ : Option σ → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous D ∧ ∀ a,
      eval (p a ∘ φ) Q = 0)
    (torsion_subgroup_reduction : ∀ m, is_etale_polynomial_presentation i (x m) (p (t m)))
    (dense : ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous D → (∀ m, eval (p (t m)) Q = 0) → ∀ a,
      eval (p a) Q = 0)
    {μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m, logHeight (x m) ≤ μ) (b : ι) :
    ∃ v : (Fin D → Option σ) → K, (∀ a, eval (p a) (map i (exists_local_hypersurface_presentation f b v)) = 0) ∧
      (b ∉ Set.range f → ∃ a, eval (p a) (map i (pderiv b (exists_local_hypersurface_presentation f b v))) ≠ 0) ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ (Fintype.card σ + 1) ^ D *
        ((Fintype.card σ + 1) ^ D * finrank ℚ K + D * μ) := by
  have := Fintype.ofFinite ι
  let φ : Option σ → ι := fun o => o.elim b f
  obtain ⟨Q, entry_condition, hQ, wed_100⟩ := dependent φ
  obtain ⟨R, hR, hw, hs⟩ :=
    homogeneous_polynomial_vanishing (complex_coordinate_condition_comp common φ) (Classical.arbitrary σ) free _ Q entry_condition
    hQ wed_100
  obtain ⟨v, v1, v2, v3, le_mul_pow_succ_of_div_le⟩ := height_bound_of_dense_specializations i (q := fun a => p a ∘ φ) (t := t)
    (x := fun m => x m ∘ φ) μ₀ (fun m => (torsion_subgroup_reduction m).imp fun c hc =>
      ⟨hc.1, congrArg (· ∘ φ) hc.2⟩)
    (fun m => (logHeight_comp_le _ _).trans (low m))
    (fun ρ hρ a => by
      simpa [exists_local_hypersurface_presentation, φ] using dense (exists_local_hypersurface_presentation f b ρ) (local_polynomial_homogeneous b ρ)
        (fun m => by simpa [exists_local_hypersurface_presentation, φ] using hρ m) a) hR hw hs
  have e : map i (exists_local_hypersurface_presentation f b v) = rename φ (∑ m, C (i (v m)) * ∏ j, X (m j)) := by
    simp only [exists_local_hypersurface_presentation, φ, map_sum, map_mul, map_prod, map_C, map_X, rename_C, rename_X]
  refine ⟨v, fun a => ?_, fun hb => ?_, v3, by simpa using le_mul_pow_succ_of_div_le⟩
  · rw [e, eval_rename]
    exact v1 a
  · simp only [← pderiv_map, e, φ, eval_pderiv_rename_option hb]
    exact v2

private theorem polynomial_density_criterion (common : complex_coordinate_condition_1 p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (torsion_subgroup_reduction : ∀ m, is_etale_polynomial_presentation i (x m) (p (t m)))
    (dense : ∀ j ≤ k + Fintype.card ι * D, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0)
    {E : ι → MvPolynomial ι K} (hE : ∀ b, (E b).IsHomogeneous D)
    (h0 : ∀ b ∉ Set.range f, ∃ a, eval (p a) (map i (E b)) ≠ 0) (r : ℕ) :
    NumberFieldPolynomials_6.point_set_condition r k f {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0} := by
  classical
  intro S hS h
  have key : ∀ (Q : MvPolynomial σ K) (j : ℕ), j ≤ k → Q.IsHomogeneous j →
      (∀ u ∈ (· ∘ f) '' {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0}, eval u Q = 0) →
        Q = 0 := by
    intro Q j hj hQ hz
    by_contra entry_condition
    let s : Finset ι := Finset.univ.filter (· ∉ Set.range f)
    have hG : (rename f Q * ∏ b ∈ s, E b).IsHomogeneous (j + ∑ _b ∈ s, D) :=
      hQ.rename_isHomogeneous.mul (IsHomogeneous.prod _ _ _ fun b _ => hE b)
    have hle : j + ∑ _b ∈ s, D ≤ k + Fintype.card ι * D := by
      rw [Finset.sum_const, smul_eq_mul]
      exact add_le_add hj (Nat.mul_le_mul_right D (Finset.card_le_univ s))
    have h1 := dense _ hle _ (hG.map i) fun m => ((torsion_subgroup_reduction m).hom_103 hG).2 (by
      rw [map_mul, map_prod, mul_eq_zero, eval_rename]
      refine or_iff_not_imp_right.2 fun hp => hz _ ⟨x m, ⟨m, rfl, fun b hb => ?_⟩, rfl⟩
      exact Finset.prod_ne_zero_iff.1 hp b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩))
    obtain ⟨a, ha⟩ := common (Option s)
      (fun o => map i (o.elim (rename f Q) fun b => E b)) fun o => by
        rcases o with _ | b
        · refine ⟨⟨j, hQ.rename_isHomogeneous.map _⟩, not_forall.1 fun hq => entry_condition ?_⟩
          refine map_injective _ i.injective ((free _ j (hQ.map _) fun a =>
            ?_).trans (map_zero _).symm)
          rw [← eval_rename, ← map_rename]
          exact hq a
        · exact ⟨⟨D, (hE b).map _⟩, h0 b (Finset.mem_filter.1 b.2).2⟩
    have h2 := h1 a
    rw [map_mul, map_mul, map_prod, map_prod] at h2
    exact mul_ne_zero (ha none) (Finset.prod_ne_zero_iff.2 fun b hb => ha (some ⟨b, hb⟩)) h2
  by_contra! eva_108
  choose! w hw using fun H hH => (h H hH).2
  refine Finset.prod_ne_zero_iff.2 (fun H hH => (h H hH).1) (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine block_polynomial_condition.block_vanishing_transfer (T := Set.univ) (fun Q j hj hQ hz u _ => by
    rw [key Q j hj hQ hz, map_zero])
    ⟨_, IsWeightedHomogeneous.prod S _ w hw⟩ ((totalDegree_finsetProd _ _).trans hS) (fun u hu =>
      ?_)
    (fun j l => y (j, l)) fun _ => trivial
  choose y' hy' hu using hu
  obtain ⟨H, hH, hz⟩ := eva_108 y' hy'
  rw [map_prod]
  refine Finset.prod_eq_zero hH ?_
  simpa only [← hu, Function.comp_apply] using hz

end

theorem complex_coordinates_of_degree_bounds {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : NumberFieldPolynomials_2.degree_coefficient_bounds e C) {K : Type}
    [Field K] [NumberField K]
    (i : K →+* ℂ) {A M ι : Type} [Fintype ι] {g n r D : ℕ}
    {p : A → ι → ℂ} (T : A → Matrix ι (Option (Fin g)) ℂ) (common : complex_coordinate_condition_1 p)
    (kernel : ∀ j (Q : MvPolynomial ι ℂ), Q.IsHomogeneous j → (∀ a, eval (p a) Q = 0) →
      ∀ a j, ∑ b, eval (p a) (pderiv b Q) * T a b j = 0) (rank : ∀ a, factorial_smul_alternating_expansion (T a) ≠ 0)
    (dependent : ∀ f : Option (Option (Fin g)) → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous D ∧
      ∀ a, eval (p a ∘ f) Q = 0) (hι : Fintype.card ι ≤ n) (hD : D ≤ n) (hg : g ≤ n) {t : M →
        A} {x : M → ι → K}
    (torsion_subgroup_reduction : ∀ m, is_etale_polynomial_presentation i (x m) (p (t m)))
    (dense : ∀ j ≤ integral_degree_bound_of_estimates e n r + n * n, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0) {η μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m,
        logHeight (x m) ≤ μ)
    (field_tower_derivation_property_of_uniformity : ∀ m π, is_etale_polynomial_presentation i π (factorial_smul_alternating_expansion (T (t m))) → η + (g + 1) * logHeight (x m) ≤ logHeight π) :
    r * η ≤ alternating_expansion_bound n * (μ + finrank ℚ K) +
      (∑ m ∈ Finset.range (integral_degree_bound_of_estimates e n r),
        C m (finrank ℚ K) : ℕ) * (1 + Real.log |(discr K : ℝ)|) := by
  classical
  obtain ⟨f, free⟩ := homogeneous_tangent_relation T common kernel fun a => Function.ne_iff.1 (rank a)
  choose ρ h_loc_7310 rho_eq_of_mem_level_two h_loc_2488 h_loc_8961 using homogeneous_dependence_bound common free dependent torsion_subgroup_reduction
    (dense D (hD.trans ((Nat.le_mul_self n).trans (Nat.le_add_left _ _)))) μ₀ low
  have inj : Function.Injective f := fun l j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ l).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have ten_101 : (g + 2) ^ D ≤ (n + 2) ^ n :=
    (Nat.pow_le_pow_left (by omega) D).trans (Nat.pow_le_pow_right (by omega) hD)
  have int_109 : Fintype.card (ι × (Fin D → Option (Option (Fin g)))) ≤ n * (n + 2) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_option,
      Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul hι ten_101
  have h_loc_18782 := Nat.mul_le_mul_left r hι
  have key := nonsingular_coordinate_bound (n := n * (n + 2) ^ n + r * n + r + n + 1) (r := r) (R := exists_universal_chart_overlap D f)
    (z := fun s : _ × _ => ρ s.1 s.2) (η := η) h inj (by omega) (by
      omega) (fun b _ => projective_chart_condition (by omega) b) μ₀
    (fun y hy => ?_) (polynomial_density_criterion (D := D - 1) common free torsion_subgroup_reduction
      (fun j hj => dense j (hj.trans (Nat.add_le_add_left (Nat.mul_le_mul hι (by omega)) _)))
      (fun b => (local_polynomial_homogeneous b (ρ b)).pderiv) rho_eq_of_mem_level_two r)
  · have hz : logHeight (fun s : _ × _ => ρ s.1 s.2) ≤
        (n * ((n + 2) ^ n * ((n + 2) ^ n + n)) : ℕ) * (μ + finrank ℚ K) := by
      refine ((plane_point_data.log_height_prod_le_sum_1 ρ h_loc_2488).trans (Finset.sum_le_sum fun b _ =>
        h_loc_8961 b)).trans ?_
      have h1 : ((Fintype.card (Option (Fin g)) : ℝ) + 1) ^ D ≤ (n + 2) ^ n := by
        rw [Fintype.card_option, Fintype.card_fin]
        exact_mod_cast ten_101
      have h2 : (D : ℝ) ≤ n := Nat.cast_le.2 hD
      have h3 : (Fintype.card ι : ℝ) ≤ n := Nat.cast_le.2 hι
      have h4 : (0 : ℝ) ≤ (n + 2) ^ n := by positivity
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      rw [mul_assoc, mul_assoc]
      gcongr
      nlinarith [mul_nonneg h4 μ₀, mul_le_mul_of_nonneg_right h2 μ₀, n.cast_nonneg (α := ℝ)]
    have h5 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 int_109) 1) hz (logHeight_nonneg _)
      (by positivity)
    rw [integral_degree_bound_of_estimates, alternating_expansion_bound]
    push_cast at key h5 ⊢
    linarith
  · obtain ⟨m, rfl, hs⟩ := hy
    simp only [chart_eval_eq_local_presentation]
    have h1 (b) (hb : b ∉ Set.range f) :
        eval (x m) (exists_local_hypersurface_presentation f b (ρ b)) = 0 ∧ eval (x m) (pderiv b (exists_local_hypersurface_presentation f b (ρ b))) ≠ 0 :=
      ⟨((torsion_subgroup_reduction m).hom_103 (local_polynomial_homogeneous b (ρ b))).1 (h_loc_7310 b _), hs b hb⟩
    refine ⟨nonsingular_local_coordinates h1, low m, fun v wed_100 => ?_⟩
    rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add_one]
    refine field_tower_derivation_property_of_uniformity m _ ?_
    obtain ⟨κ, hκ, hp⟩ := torsion_subgroup_reduction m
    have h2 := hypersurface_derivative_relation i hκ h1 wed_100 (T (t m)) fun b _ j => by
      rw [← hp, ← map_hypersurface_presentation]
      exact kernel D _ ((local_polynomial_homogeneous b (ρ b)).map _) (h_loc_7310 b) _ j
    exact ⟨_, fun o => rank (t m) (h2.trans (by rw [o, zero_smul])), h2⟩

end NumberFieldEmbeddings_1

section

open ExplicitBounds_1 ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Module

open Polynomial IntermediateField in
private theorem exists_galois_extension_finrank_le_factorial (F : padic_galois_group) [NumberField F] :
    ∃ (L : padic_galois_group) (_ : NumberField L) (_ : IsGalois ℚ L), F ≤ L ∧
      finrank ℚ L ≤ (finrank ℚ F).factorial := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have int : IsIntegral ℚ α := .of_finite ℚ α
  have sep := (minpoly.irreducible int).separable
  have := adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ rational_alg_closure)))
  have := IsSplittingField.finiteDimensional (adjoin ℚ ((minpoly ℚ α).rootSet rational_alg_closure))
    (minpoly ℚ α)
  have : Fact ((minpoly ℚ α).map (algebraMap ℚ rational_alg_closure)).Splits := ⟨IsAlgClosed.splits _⟩
  refine ⟨adjoin ℚ ((minpoly ℚ α).rootSet rational_alg_closure), {}, .of_separable_splitting_field sep, ?_,
    ?_⟩
  · refine (lift_top ℚ F).ge.trans ?_
    rw [← hα, lift_adjoin_simple, adjoin_simple_le_iff]
    exact subset_adjoin _ _ ((mem_rootSet_of_ne (minpoly.ne_zero int)).2
      (minpoly.aeval_algHom _ F.val α))
  · rw [(IsSplittingField.algEquiv _ (minpoly ℚ α)).toLinearEquiv.finrank_eq,
      ← Polynomial.Gal.card_of_separable sep]
    refine (Nat.card_le_card_of_injective _
      (Polynomial.Gal.galActionHom_injective _ rational_alg_closure)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, card_rootSet_eq_natDegree sep this.1]
    exact Nat.factorial_le (minpoly.natDegree_le α)

variable {K : padic_galois_group} [NumberField K] {A : ProperIntegralVariety K} {e : rational_alg_closure →+* ℂ} {g k N : ℕ}
    {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : period_coordinate_space (Fin g) →+ dedekind_domain_field_condition_2.complex_realization_1 A e}

theorem exists_galois_extension_finrank_le (t : dedekind_domain_field_condition_2.VarietyPeriodMap A Ω j) (k₀ : k ≠ 0) (exponent : ∀ l,
    j (k • period_lattice_vector l) = 0) (N₀ : N ≠ 0) (h_loc_9582 : 8 ∣ N) :
    ∃ (L : padic_galois_group) (_ : NumberField L) (_ : IsGalois ℚ L), K ≤ L ∧
      finrank ℚ L ≤ (((4 * N ^ 2 * k) ^ (2 * g)).factorial * finrank ℚ K * 16).factorial ∧
      ∀ (σ : RingAut ℂ) (hσ : ∀ z ∈ K, σ (e z) = e z), (∀ z ∈ L, σ (e z) = e z) → ∀ a a',
        admissible_period_coordinates a →
        dedekind_domain_field_condition_2.complex_realization_endomorphism A hσ (j a) = j a' → ∃ t : ℂ,
          σ ∘ exi_109 N Ω ((N : ℝ) • a) = t • exi_109 N Ω ((N : ℝ) • a') := by
  have s := t.sg
  obtain ⟨ε, hε⟩ := operator_compatibility.exists_algebraic_phase_lift e
  obtain ⟨_, _, X, π, definable_vector_combination, rfl, hπ⟩ := dedekind_domain_field_condition_2.exists_algebraic_theta_uniformization t hε
  have T₀ : 4 * N ^ 2 * k ≠ 0 := by positivity
  have fin := finite_nsmul_kernel arithmetic_geometry_principle_1 A T₀
  obtain ⟨L₁, _, le₁, log_106, h_loc_20612⟩ := IdealMatrices.torsion_action_of_finite_stabilizer
    (DistribMulAction.toAddMonoidEnd (number_field_extension_data_1 K) (weierstrass_representation_space A))
      fin (arithmetic_geometry_principle_1 _ A _ T₀).2.le (exists_finite_fixing_set fin)
  obtain ⟨L₂, _, le₂, root, logarithmic_constant_1, -⟩ :=
    IdealMatrices.exi_133 (K := L₁) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by rw [map_pow, hε, map_one, ← zpow_natCast, ← phase_int_mul,
      complex_phase_eq_of_even_shift_1 (t      := 0) 1 (by push_cast; ring), complex_phase_zero]))
  obtain ⟨L, _, _, h_loc_13081, h_arg_14606⟩ := exists_galois_extension_finrank_le_factorial L₂
  rw [t.dim] at log_106
  refine ⟨L, ‹_›, ‹_›, le₁.trans (le₂.trans h_loc_13081), h_arg_14606.trans (Nat.factorial_le
    (logarithmic_constant_1.trans (Nat.mul_le_mul_right _ log_106))), fun σ hσ hL a a' r p => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_induced_field_map e hσ
  replace hL (z) (m : z ∈ L₂) : γ.1 z = z := e.injective ((hγ z).symm.trans (hL z (h_loc_13081 m)))
  have inj := map_abelian_variety_points_injective A (i := algebraMap K rational_alg_closure) e rfl
  have act (Q : weierstrass_representation_space A) :
    dedekind_domain_field_condition_2.complex_realization_endomorphism A hσ (variety_base_change.map_abelian_variety_points A e rfl Q) = variety_base_change.map_abelian_variety_points A e rfl (γ • Q) :=
    (dedekind_domain_field_condition_2.ring_hom_comp_compatibility rfl _ _ (aut_comp_base_embedding hσ) Q).trans
      (dedekind_domain_field_condition_2.ring_hom_comp_compatibility (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * N ^ 2 * k) (Q : weierstrass_representation_space A) (h : n • Q = 0) : γ • Q = Q :=
    (h_loc_20612 γ).1 (fun z m => hL z (le₂ m)) Q (d.elim fun c q => by rw [q, mul_nsmul, h, nsmul_zero])
  have zero (a) (h : a ∈ prime_matrix_lattice _) : π (k • a) = 0 :=
    inj ((mem_period_lattice_iff_exists_vector.1 (differential_mem_period_lattice_iff.2 h)).elim fun l q => by
    rw [map_nsmul, map_nsmul, hπ, q, ← map_nsmul, exponent, map_zero])
  obtain ⟨c, θ, dyadic_quadratic_valuation_bound, law⟩ := (definable_vector_combination.period_compatibility_of_lattice k₀ zero).exists_equivariant_lattice_map
  obtain ⟨a, rfl⟩ := exists_differential_of_admissible_periods r
  obtain ⟨n, n₀, q⟩ := exists_nonzero_smul_mem_matrix_set a
  obtain ⟨U, ⟨-, u₁⟩, finite_index_system_data⟩ :=
    law γ (definable_vector_combination.compatibility_of_fixes_torsion k₀ zero (hL _ root) (fix (Nat.mul_dvd_mul_right
    ((h_loc_9582.trans (dvd_pow_self N two_ne_zero)).mul_left 4) k))) (4 * N ^ 2 * n) (by positivity)
  replace finite_index_system_data : ∀ a, (4 * N ^ 2 * n) • a ∈ prime_matrix_lattice _ → γ • π a = π (U a) :=
    fun a h => finite_index_system_data a h ()
  have affine_map_intertwines := X.measure_estimate_of_continuous_graph.affine_map_intertwines 2 le_rfl
  have up {m n : ℕ} {a : matrix_parameter_space (Fin g)} (d : m ∣ n) (h : m • a ∈ prime_matrix_lattice _) :
    n • a ∈ prime_matrix_lattice _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one (a) (h : (4 * N ^ 2) • a ∈ prime_matrix_lattice _) : U a - a ∈ prime_matrix_lattice _ :=
    definable_vector_combination.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← finite_index_system_data a (up (dvd_mul_right _ _) h),
      fix dvd_rfl _ (by rw [← map_nsmul, mul_nsmul, zero _ h]), sub_self])
  have c₀ : c ≠ 0 := (exists_nonzero_residue_sum dyadic_quadratic_valuation_bound 0).elim fun _ => left_ne_zero_of_mul
  have val (m a b) :
    theta_period_value m X.Ω (geometric_differential a) b = c * e (residue_matrix_weight m ε θ a b) := by
    rw [← theta_period_geometric_differential, residue_matrix_weight, residue_matrix_weight, map_mul, dyadic_quadratic_valuation_bound.ex, dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing,
      mul_left_comm]
  replace q := up (dvd_mul_left n (4 * N ^ 2)) q
  have key (b) :
    σ (theta_period_value N X.Ω (geometric_differential a) b) = σ c / c * theta_period_value N X.Ω
    (geometric_differential (U a)) b := by
    obtain ⟨y, y₁, y₂, y₃⟩ :=
      exists_lattice_translation affine_map_intertwines N₀ (fun x h => one x (up ⟨2, by
        ring⟩ h)) (nsmul_residue_mem_lattice N₀ b)
    have rational_matrix_bound_of_similitude := up (n := 4 * N ^ 2 * n) ⟨4 * N * n, by ring⟩ (nsmul_residue_mem_lattice N₀ b)
    have skew_adjoint_of_hermitian_contraction : (4 * N ^ 2 * n) • N • a ∈ prime_matrix_lattice _ := by rw [smul_comm]; exact nsmul_mem q N
    have valuation_bound_polynomial_eval := (even_theta_relations s one_ne_zero).eve_101 (N • U a + matrix_parameter_of_residues b) y y₁
    beta_reduce at valuation_bound_polynomial_eval
    rw [dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at valuation_bound_polynomial_eval
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀,
      residue_matrix_weight, residue_matrix_weight, map_mul γ.1,
      (u₁ _ rational_matrix_bound_of_similitude).2 _ skew_adjoint_of_hermitian_contraction, (u₁ _ (by rw [smul_add]; exact add_mem skew_adjoint_of_hermitian_contraction rational_matrix_bound_of_similitude)).1, map_add, map_nsmul, y₂,
        ← add_assoc, valuation_bound_polynomial_eval,
      ← mul_assoc, ← affine_map_intertwines.add, ← mul_one (ε (matrix_parameter_pairing (matrix_parameter_of_residues b) _)), ← y₃,
        ← affine_map_intertwines.add]
    congr 4
    simp only [matrix_parameter_pairing, Prod.fst_add, Prod.snd_add, add_dotProduct,
      dotProduct_comm (N • U a).1,
      dotProduct_comm (N • U a).2]
    ring
  obtain ⟨l, hl⟩ := mem_period_lattice_iff_exists_vector.1 (t.ker.1 (show j (geometric_differential (U a) - a') = 0 by
    rw [map_sub, ← p, ← hπ, ← hπ, act, finite_index_system_data a q, sub_self]))
  rw [sub_eq_iff_eq_add'.1 hl, s.theta_period_value_translate (even_iff_two_dvd.2 (.trans (by
    decide) h_loc_9582))] at key
  refine ⟨σ c / c * complex_phase (N ^ 2 * real_pairing a' (period_lattice_vector l)), funext fun b => ?_⟩
  rw [Function.comp_apply, Pi.smul_apply, period_coordinate_eval_eq s, period_coordinate_eval_eq s,
    smul_eq_mul, mul_assoc]
  exact key b

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Module NumberField Height

variable {g k M : ℕ}

section
variable {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : SeparatingFormFamily g k C Γ)

theorem SeparatingFormFamily.normalized_coordinates_mem {n : ℕ} (n₀ : n ≠ 0) :
    ∃ Y : SeparatingFormFamily g (k * n) C Γ, Y.Ω = X.Ω ∧ Y.action = X.action ∧
    ∀ a, Y.map a = X.map ((n : ℝ)⁻¹ • a) := by
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  have back (a : period_coordinate_space (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ r₀]
  have down (a : period_coordinate_space (Fin g)) (h : X.map ((n : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
    rw [← back a, map_nsmul, h, smul_zero]
  refine ⟨⟨X.Ω, X.map.comp (LinearMap.lsmul ℝ _ (n : ℝ)⁻¹).toAddMonoidHom, X.action, X.exi_130,
    mul_ne_zero X.ne_zero n₀, fun y => ?_, fun a h => ?_, fun l => ?_, fun σ => ?_⟩, rfl, rfl,
      fun _ => rfl⟩
  · obtain ⟨a, rfl⟩ := X.surjective y
    exact ⟨(n : ℝ) • a, congrArg X.map (inv_smul_smul₀ r₀ a)⟩
  · obtain ⟨l, hl⟩ := X.integral _ h
    exact ⟨(n : ℤ) • l, by
      rw [period_lattice_vector_zsmul, ← hl, Int.cast_natCast]; exact (smul_inv_smul₀ r₀ a).symm⟩
  · refine (congrArg X.map ?_).trans (X.exponent l)
    change (n : ℝ)⁻¹ • (k * n) • period_lattice_vector l = _
    rw [mul_smul, smul_comm, smul_comm _ n, back]
  · obtain ⟨F, integral_of_derivation_valuation_bounds, period, law⟩ := X.conjugate σ
    refine ⟨F, integral_of_derivation_valuation_bounds, fun l h => period l (down l h), fun m m₀ => ?_⟩
    obtain ⟨U, d, h⟩ := law m m₀
    refine ⟨U, d, fun a o => ⟨?_, (h a (down _ o)).2.1, fun b q =>
      (h a (down _ o)).2.2 b (down _ q)⟩⟩
    exact (h ((n : ℝ)⁻¹ • a) ((congrArg X.map (smul_comm _ _ _)).trans o)).1.trans
      (congrArg X.map (U.map_smul _ _))

theorem SeparatingFormFamily.period_subgroup_kernel_bounds {u : (Fin g → ℂ) → C} (map : ∀ a, X.map a = u (period_vector X.Ω a)) :
    (∀ z, u z = 0 → z ∈ period_subgroup_locus X.Ω) ∧ ∀ z ∈ period_subgroup_locus X.Ω, k • u z = 0 := by
  have exists_pow_fix_of_is_algebraic (m : polynomial_map_family_condition g → ℤ) :
      period_vector X.Ω (period_lattice_vector (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, period_vector]
    rfl
  refine ⟨fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.exi_130.exists_period_linear_equiv
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (exists_pow_fix_of_is_algebraic (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (congrArg (fun v => k • u v) (exists_pow_fix_of_is_algebraic m)).symm.trans ?_
    rw [← map, ← map_nsmul, X.exponent]

private theorem SeparatingFormFamily.finite_scaled_torsion_values (M₀ : M ≠ 0) (d : 16 * k ∣ M) (κ : ℂ) :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = κ * X.base_estimate_of_norm_transform b x}.Finite := by
  have pos : 0 < 2 * M ^ 2 := by positivity
  have one : complex_phase (1 / M ^ 2) ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [← zpow_natCast, ← phase_int_mul, complex_phase_eq_of_even_shift_1 (t := 0) 1 (by push_cast; field_simp; ring),
      complex_phase_zero]
  refine (((Polynomial.nthRoots (2 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.image2
    (fun u r => κ * (u * theta_coefficient M X.Ω r)) Set.finite_univ).insert 0).subset ?_
  rintro _ ⟨b, x, hx, rfl⟩
  rcases X.exists_theta_coefficient_phase M₀ d b hx with v | ⟨n, r, v⟩
  · exact .inl (by rw [v, mul_zero])
  refine .inr ⟨complex_phase (1 / M ^ 2) ^ n, ?_, r, trivial, by rw [v]⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots pos, ← zpow_natCast,
    ← _root_.zpow_mul,
    mul_comm n, _root_.zpow_mul, zpow_natCast, one, _root_.one_zpow]

end

variable {K : padic_galois_group} [NumberField K] {A : AbelianVariety_2 K} {e : rational_alg_closure →+* ℂ}
    {F : Com_100 A e g}
  {X : SeparatingFormFamily g k (integral_realization_type A (e.comp (algebraMap K rational_alg_closure))) (fixing_subgroup (e '' K))}

omit [NumberField K] in
private theorem Com_100.Isc_100.exists_finite_set_controlling_torsion_action (c : F.Isc_100 X) {N : ℕ} (N₀ : N ≠ 0) :
    ∃ S : Finset rational_alg_closure,
    ∀ σ : fixing_subgroup (e '' K), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, N • y = 0 →
      X.action σ y = y := by
  obtain ⟨S, hS⟩ :=
    exists_finite_fixing_set (s := {P | N • P = 0})
    (finite_nsmul_kernel arithmetic_geometry_principle_1 (dedekind_domain_field_condition_2.proper_model A) N₀)
  refine ⟨S, fun σ h y hy => ?_⟩
  obtain ⟨P, hP, rfl⟩ := F.product_geodesic_apply N₀ hy
  obtain ⟨γ, hγ⟩ := exists_lift_complex_automorphism e σ.1
  let s : faltings_field_data K := ⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩
  exact (c.wit_101 (γ := s) (fun z => (hγ z).symm) P).trans
    (congrArg _ (hS s (fun z m => e.injective ((hγ z).trans (h z m))) P hP))

theorem Com_100.Isc_100.scaled_torsion_value_fixed (c : F.Isc_100 X) (M₀ : M ≠ 0) (d : 16 * k ∣ M) :
    ∃ (B : ℕ) (κ ω : ℂ), κ ≠ 0 ∧ X.finite_lattice_configuration M B ω ∧ ∀ b, X.AlgebraicTorsionValues M B (κ • X.base_estimate_of_norm_transform b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 →
        σ (κ * X.base_estimate_of_norm_transform b x) = κ * X.base_estimate_of_norm_transform b x := by
  obtain ⟨S, hS⟩ := c.exists_finite_set_controlling_torsion_action (N := (16 * M) ^ 2) (by positivity)
  obtain ⟨N, hN, map⟩ := c.1
  obtain ⟨ker, exp⟩ := X.period_subgroup_kernel_bounds (u := fun z => F.exp (N *ᵥ z)) map
  obtain ⟨e', ε, _, _, Y, ρ, -, eq, -⟩ :=
    dedekind_domain_field_condition_2.abelian_exponential_periods (A := dedekind_domain_field_condition_2.proper_model A) (u := F.exp) F.dim_eq
    ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩ X.exi_130 hN X.ne_zero
    (fun z o => (ker z o).imp fun _ => Eq.symm) fun a => exp _ ⟨a, rfl⟩
  have dyadic_quadratic_valuation_bound := eq ▸ Y.dyadic_quadratic_valuation_bound
  have even : Even M := even_iff_two_dvd.2 (.trans (.mul_right (by decide) _) d)
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (theta_coefficient_ne_zero X.exi_130 even M₀)
  have alg := fun b m x (m₀ : m ≠ 0) => X.is_algebraic_of_torsion M₀ d dyadic_quadratic_valuation_bound n₀ b (x := x) m₀
  have fin := X.finite_scaled_torsion_values M₀ d (theta_coefficient M X.Ω b₀)⁻¹
  generalize hW :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = (theta_coefficient M X.Ω b₀)⁻¹ * X.base_estimate_of_norm_transform b x} = W at fin
  have : Finite (W ∪ e '' S : Set ℂ) := fin.union (S.finite_toSet.image e)
  let L := IntermediateField.adjoin ℚ (W ∪ e '' S)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (h | ⟨z, -, rfl⟩)
    · obtain ⟨b, x, hx, rfl⟩ := hW.ge h
      exact (alg b M x M₀ hx).isIntegral
    · exact (((AlgebraicClosure.isAlgebraic ℚ).1 z).algHom e.toRatAlgHom).isIntegral)
  have : NumberField L := {}
  have mem {z} (h : z ∈ W ∪ e '' S) : z ∈ L := IntermediateField.subset_adjoin ℚ _ h
  have val {b x} (hx : X.map (M • x) = 0) : (theta_coefficient M X.Ω b₀)⁻¹ * X.base_estimate_of_norm_transform b x ∈ W :=
    hW.le ⟨b, x, hx, rfl⟩
  obtain ⟨ω, low, orbit, fix⟩ :=
    exists_bounded_orbit_generator (algebraMap L ℂ) (B := finrank ℚ L + (discr L).natAbs)
    le_self_add le_add_self
  generalize finrank ℚ L + (discr L).natAbs = B at low orbit
  obtain ⟨r, hr⟩ :=
    ((fin.preimage (f := algebraMap L ℂ) (algebraMap L ℂ).injective.injOn).image
    logHeight₁).bddAbove
  obtain ⟨H, hH⟩ := exists_nat_ge r
  refine ⟨B * 2 ^ B + 2 + B + H, (theta_coefficient M X.Ω b₀)⁻¹, ω, inv_ne_zero n₀, ⟨low.mono (Nat.cast_le.2 (by
    omega)),
    (Set.encard_le_encard (by
      rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (orbit.trans (Nat.cast_le.2 (by omega))),
    fun σ u => hS σ fun z m => fix _ u ⟨_, mem (.inr ⟨z, m, rfl⟩)⟩⟩, fun b =>
      ⟨⟨alg b, fun x hx => ?_⟩,
    fun σ u x hx => fix σ u ⟨_, mem (.inl (val hx))⟩⟩⟩
  exact ⟨L, _, _, algebraMap L ℂ, ⟨_, mem (.inl (val hx))⟩, rfl,
    ((hr ⟨_, val hx, rfl⟩).trans hH).trans
    ((Nat.cast_le.2 le_add_self).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Nat.one_le_cast.2 finrank_pos)))⟩

end NumberFieldEmbeddings_1

end
