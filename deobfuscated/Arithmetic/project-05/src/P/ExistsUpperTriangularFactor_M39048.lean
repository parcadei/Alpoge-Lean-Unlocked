import P.MemRangeOfIsAlgebraic_M16497
import P.FactorialSmulAlternatingExpansion_M27288
import P.HomogeneousRelationOfDenseMultiples_M42173
import P.EvalWeightedHomogeneousScale_M55301
import P.SubmoduleBoundOfFiniteRingBounds_M14940
import P.ExistsAuxiliaryOfOrbitApproximation_M01556

namespace NumberFieldEmbeddings_1

open MvPolynomial Height plane_point_data NumberFieldPolynomials_6

section
variable {A M ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ] {p : A → ι → ℂ} {t : M →
    A} {x : M → ι → ℚ}
  {f : σ → ι} {D k : ℕ}

omit [Fintype ι] in
private theorem complex_coordinate_condition_comp (common : complex_coordinate_condition_1 p) {κ : Type} (φ : κ → ι) :
    complex_coordinate_condition_1 fun a => p a ∘ φ := fun τ _ H hH => by
  simpa only [eval_rename] using common τ (fun s => rename φ (H s)) fun s =>
    ⟨(hH s).1.imp fun _ h => h.rename_isHomogeneous, by simpa only [eval_rename] using (hH s).2⟩

omit [Fintype ι] in
theorem exists_homogeneous_dependence [Finite ι] [Nonempty σ] (common : complex_coordinate_condition_1 p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (dependent : ∀ φ : Option σ → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous D ∧ ∀ a,
      eval (p a ∘ φ) Q = 0)
    (torsion_subgroup_reduction : ∀ m, is_etale_polynomial_presentation (algebraMap ℚ ℂ) (x m) (p (t m)))
    (dense : ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous D → (∀ m, eval (p (t m)) Q = 0) → ∀ a,
      eval (p a) Q = 0)
    {μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m, logHeight (x m) ≤ μ) (b : ι) :
    ∃ v : (Fin D → Option σ) → ℚ, (∀ a, eval (p a) (map (algebraMap ℚ ℂ) (exists_local_hypersurface_presentation f b v)) = 0) ∧
      (b ∉ Set.range f → ∃ a, eval (p a) (map (algebraMap ℚ ℂ) (pderiv b (exists_local_hypersurface_presentation f b v))) ≠ 0) ∧
        (∃ m, v m = 1) ∧
      logHeight v ≤ (Fintype.card σ + 1) ^ D * ((Fintype.card σ + 1) ^ D + D * μ) := by
  have := Fintype.ofFinite ι
  let φ : Option σ → ι := fun o => o.elim b f
  obtain ⟨Q, entry_condition, hQ, wed_100⟩ := dependent φ
  obtain ⟨R, hR, hw, hs⟩ :=
    homogeneous_polynomial_vanishing (complex_coordinate_condition_comp common φ) (Classical.arbitrary σ) free _ Q entry_condition
    hQ wed_100
  obtain ⟨v, v1, v2, v3, le_mul_pow_succ_of_div_le⟩ :=
    height_bound_of_dense_specializations (algebraMap ℚ ℂ) (q := fun a => p a ∘ φ) (t := t)
    (x := fun m => x m ∘ φ) μ₀ (fun m => (torsion_subgroup_reduction m).imp fun c hc =>
      ⟨hc.1, congrArg (· ∘ φ) hc.2⟩)
    (fun m => (logHeight_comp_le _ _).trans (low m))
    (fun ρ hρ a => by
      simpa [exists_local_hypersurface_presentation, φ] using dense (exists_local_hypersurface_presentation f b ρ) (local_polynomial_homogeneous b ρ)
        (fun m => by simpa [exists_local_hypersurface_presentation, φ] using hρ m) a) hR hw hs
  have e : map (algebraMap ℚ ℂ) (exists_local_hypersurface_presentation f b v) = rename φ (∑ m, C (algebraMap ℚ ℂ (v m)) * ∏ j,
    X (m j)) := by
    simp only [exists_local_hypersurface_presentation, φ, map_sum, map_mul, map_prod, map_C, map_X, rename_C, rename_X]
  refine ⟨v, fun a => ?_, fun hb => ?_, v3, by simpa using le_mul_pow_succ_of_div_le⟩
  · rw [e, eval_rename]
    exact v1 a
  · simp only [← pderiv_map, e, φ, eval_pderiv_rename_option hb]
    exact v2

theorem dense_polynomial_test (common : complex_coordinate_condition_1 p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (torsion_subgroup_reduction : ∀ m, is_etale_polynomial_presentation (algebraMap ℚ ℂ) (x m) (p (t m)))
    (dense : ∀ j ≤ k + Fintype.card ι * D, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0)
    {E : ι → MvPolynomial ι ℚ} (hE : ∀ b, (E b).IsHomogeneous D)
    (h0 : ∀ b ∉ Set.range f, ∃ a, eval (p a) (map (algebraMap ℚ ℂ) (E b)) ≠ 0) (r : ℕ) :
    NumberFieldPolynomials_6.point_set_condition r k f {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0} := by
  classical
  intro S hS h
  have key : ∀ (Q : MvPolynomial σ ℚ) (j : ℕ), j ≤ k → Q.IsHomogeneous j →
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
    have h1 := dense _ hle _ (hG.map (algebraMap ℚ ℂ)) fun m =>
      ((torsion_subgroup_reduction m).hom_103 hG).2 (by
      rw [map_mul, map_prod, mul_eq_zero, eval_rename]
      refine or_iff_not_imp_right.2 fun hp => hz _ ⟨x m, ⟨m, rfl, fun b hb => ?_⟩, rfl⟩
      exact Finset.prod_ne_zero_iff.1 hp b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩))
    obtain ⟨a, ha⟩ := common (Option s)
      (fun o => map (algebraMap ℚ ℂ) (o.elim (rename f Q) fun b => E b)) fun o => by
        rcases o with _ | b
        · refine ⟨⟨j, hQ.rename_isHomogeneous.map _⟩, not_forall.1 fun hq => entry_condition ?_⟩
          refine map_injective _ (algebraMap ℚ ℂ).injective ((free _ j (hQ.map _) fun a =>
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

theorem homogeneous_kernel_bound {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : NumberFieldPolynomials_2.degree_coefficient_bounds e C) {A M ι : Type}
    [Fintype ι] {g n r D : ℕ}
    {p : A → ι → ℂ} (T : A → Matrix ι (Option (Fin g)) ℂ) (common : complex_coordinate_condition_1 p)
    (kernel : ∀ j (Q : MvPolynomial ι ℂ), Q.IsHomogeneous j → (∀ a, eval (p a) Q = 0) →
      ∀ a j, ∑ b, eval (p a) (pderiv b Q) * T a b j = 0) (rank : ∀ a, factorial_smul_alternating_expansion (T a) ≠ 0)
    (dependent : ∀ f : Option (Option (Fin g)) → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous D ∧
      ∀ a, eval (p a ∘ f) Q = 0) (hι : Fintype.card ι ≤ n) (hD : D ≤ n) (hg : g ≤ n) {t : M →
        A} {x : M → ι → ℚ}
    (torsion_subgroup_reduction : ∀ m, is_etale_polynomial_presentation (algebraMap ℚ ℂ) (x m) (p (t m)))
    (dense : ∀ j ≤ integral_degree_bound_of_estimates e n r + n * n, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0) {η μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m,
        logHeight (x m) ≤ μ)
    (field_tower_derivation_property_of_uniformity : ∀ m π, is_etale_polynomial_presentation (algebraMap ℚ ℂ) π (factorial_smul_alternating_expansion (T (t m))) →
      η + (g + 1) * logHeight (x m) ≤ logHeight π) :
    r * η ≤ alternating_expansion_bound n * (μ + 1) + (∑ m ∈ Finset.range (integral_degree_bound_of_estimates e n r), C m 1 : ℕ) := by
  classical
  obtain ⟨f, free⟩ := homogeneous_tangent_relation T common kernel fun a => Function.ne_iff.1 (rank a)
  choose ρ h_loc_7310 rho_eq_of_mem_level_two h_loc_2488 h_loc_8961 using exists_homogeneous_dependence common free dependent torsion_subgroup_reduction
    (dense D (hD.trans ((Nat.le_mul_self n).trans (Nat.le_add_left _ _)))) μ₀ low
  have inj : Function.Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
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
    (fun y hy => ?_) (dense_polynomial_test (D := D - 1) common free torsion_subgroup_reduction
      (fun j hj => dense j (hj.trans (Nat.add_le_add_left (Nat.mul_le_mul hι (by omega)) _)))
      (fun b => (local_polynomial_homogeneous b (ρ b)).pderiv) rho_eq_of_mem_level_two r)
  · have hz : logHeight (fun s : _ × _ => ρ s.1 s.2) ≤
        (n * ((n + 2) ^ n * ((n + 2) ^ n + n)) : ℕ) * (μ + 1) := by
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
    rw [Rat.numberField_discr, Module.finrank_self, Int.cast_one, abs_one, Real.log_one, add_zero,
      mul_one] at key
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
    have h2 := hypersurface_derivative_relation (algebraMap ℚ ℂ) hκ h1 wed_100 (T (t m)) fun b _ j => by
      rw [← hp, ← map_hypersurface_presentation]
      exact kernel D _ ((local_polynomial_homogeneous b (ρ b)).map _) (h_loc_7310 b) _ j
    exact ⟨_, fun o => rank (t m) (h2.trans (by rw [o, zero_smul])), h2⟩

end NumberFieldEmbeddings_1

section

open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Module

variable {g k N q q' r : ℕ} {ι : Type} {X : ComplexTorusAction g k ⊤} {ψ : ι → period_coordinate_space (Fin g) →
    ℂ} {E : period_coordinate_space (Fin g) → ℂ}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem ComplexTorusAction.torsion_encard_le {Γ : Subgroup (RingAut ℂ)} (X : ComplexTorusAction g k Γ) {n : ℕ}
    (n₀ : n ≠ 0) :
    {y : matrix_parameter_space (Fin g) ⧸ X.lattice | n • y = 0}.encard ≤ ((n * k) ^ (2 * g) : ℕ) := by
  have m₀ : n * k ≠ 0 := mul_ne_zero n₀ X.ne_zero
  refine (Set.encard_le_encard (t := (fun b : paired_residue_indices (Fin g) (n * k) =>
    ((k • matrix_parameter_of_residues b : matrix_parameter_space (Fin g)) : _ ⧸ X.lattice)) ''
    Set.univ) fun y hy => ?_).trans ((Set.encard_image_le _ _).trans_eq ?_)
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    have e : k • (k : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 X.ne_zero)]
    obtain ⟨b, hb⟩ := exists_residue_pair_mod_lattice (c := (k : ℚ)⁻¹ • a) m₀ (by
      rw [mul_smul, e]
      exact X.le ((QuotientAddGroup.eq_zero_iff (n • a)).1 hy))
    refine ⟨b, trivial, (QuotientAddGroup.eq_iff_sub_mem.2 ?_).symm⟩
    simpa only [smul_sub, e] using X.exponent _ hb
  · simp [two_mul, pow_add]

private theorem finite_galois_of_rational_fixed_field {L Q : Type} [Field L] [CharZero L] [Group Q] [Finite Q]
    [MulSemiringAction Q L]
    (h : ∀ x : L, (∀ s : Q, s • x = x) → ∃ y : ℚ, y = x) :
    Module.Finite ℚ L ∧ IsGalois ℚ L ∧ finrank ℚ L ≤ Nat.card Q := by
  have := Fintype.ofFinite Q
  let e : ℚ ≃+* FixedPoints.subfield Q L :=
    .ofBijective (algebraMap _ _) ⟨RingHom.injective _, fun x => by
    obtain ⟨y, hy⟩ := h x x.2
    exact ⟨y, Subtype.ext (by simpa using hy)⟩⟩
  have c : (algebraMap ℚ L).comp e.symm = (RingEquiv.refl L : L →+* L).comp (algebraMap _ L) :=
    RingHom.ext fun x => by
      obtain ⟨y, rfl⟩ := e.surjective x
      simp
  refine ⟨Module.Finite.of_equiv_equiv e.symm (.refl L) c,
    IsGalois.of_equiv_equiv (f := e.symm) (g := .refl L) c, ?_⟩
  rw [← Algebra.finrank_eq_of_equiv_equiv e.symm (.refl L) c, Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_le_card Q L

theorem exists_field_of_fixed_elements (H : Subgroup (RingAut ℂ)) [H.Normal] (h : H.index ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (i : L →+* ℂ),
      finrank ℚ L ≤ H.index ∧
      (∀ z, (∀ σ ∈ H, σ z = z) → z ∈ i.range) ∧ ∀ s : L ≃ₐ[ℚ] L, ∃ σ : RingAut ℂ, ∀ x,
        σ (i x) = i (s x) := by
  have : Finite (RingAut ℂ ⧸ H) := Nat.finite_of_card_ne_zero h
  let : MulSemiringAction (RingAut ℂ ⧸ H) (FixedPoints.subfield H ℂ) :=
    inferInstanceAs (MulSemiringAction (RingAut ℂ ⧸ H) (FixedPoints.subring ℂ H))
  obtain ⟨f, G, d⟩ :=
    finite_galois_of_rational_fixed_field (L := FixedPoints.subfield H ℂ) (Q := RingAut ℂ ⧸ H) fun x hx => by
    obtain ⟨n, hn⟩ := exists_frobenius_pow_mem_of_fixed 1 (algebraMap ℚ ℂ).fieldRange (x := x) fun σ _ =>
      congrArg Subtype.val (hx (σ : RingAut ℂ))
    rw [one_pow, pow_one] at hn
    exact hn.imp fun y hy => Subtype.ext (by simpa using hy)
  have : Countable (FixedPoints.subfield H ℂ) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  refine ⟨FixedPoints.subfield H ℂ, inferInstance, {}, G, Subfield.subtype _, d,
    fun z hz => ⟨⟨z, fun σ => hz σ σ.2⟩, rfl⟩, fun s => ?_⟩
  exact exists_aut_mapping_embeddings _ ((Subfield.subtype _).comp s.toRingEquiv.toRingHom)

private theorem ComplexTorusAction.exists_planar_distance_representation (X : ComplexTorusAction g k ⊤) {n : ℕ} (n₀ : n ≠ 0) :
    ∃ (H : Subgroup (RingAut ℂ)) (_ : H.Normal), H.index ≠ 0 ∧
      H.index ≤ ((n * k) ^ (2 * g)).factorial ∧
      ∀ σ ∈ H, ∀ y, n • y = 0 → X.action ⟨σ, trivial⟩ y = y := by
  let T := {y : matrix_parameter_space (Fin g) ⧸ X.lattice | n • y = 0}
  have : Finite T := Set.finite_of_encard_le_coe (X.torsion_encard_le n₀)
  have card : Nat.card T ≤ (n * k) ^ (2 * g) := by
    have := X.torsion_encard_le n₀
    rw [← Set.Finite.cast_ncard_eq ‹Finite T›] at this
    exact_mod_cast this
  let : MulAction (RingAut ℂ) T :=
    { smul σ y := ⟨X.action ⟨σ, trivial⟩ y.1, (map_nsmul _ _ _).symm.trans (by rw [y.2, map_zero])⟩
      one_smul y := Subtype.ext congr($(map_one X.action) y.1)
      mul_smul σ τ y := Subtype.ext congr($(map_mul X.action ⟨σ, trivial⟩ ⟨τ, trivial⟩) y.1) }
  refine ⟨(MulAction.toPermHom (RingAut ℂ) T).ker, inferInstance, ?_, ?_, fun σ h y hy =>
    congr(($h ⟨y, hy⟩).1)⟩
  · rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  · rw [Subgroup.index_ker]
    exact (Subgroup.card_le_card_group _).trans (Nat.card_perm.trans_le (Nat.factorial_le card))

private theorem ComplexTorusAction.exists_upper_triangular_factor {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {σ : Γ}
    {a : matrix_parameter_space (Fin g)}
    (q : ℕ) (ha : X.action σ a = a) : ∃ c : ℂ, c ≠ 0 ∧ ∀ F F', period_function_condition_1 X.Ω X.lattice q F' →
      galois_period_compatibility σ.1 (X.action σ) F F' → σ.1 (F (geometric_differential a)) = c * F' (geometric_differential a) := by
  obtain ⟨n, n₀, hn⟩ : ∃ n ≠ 0, n • a ∈ prime_matrix_lattice (Fin g) := by
    have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : ∃ z : ℤ, m • x = z := by
      obtain ⟨c, rfl⟩ := h
      exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
    refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by
      positivity, mem_prime_matrix_lattice_iff_1.2 ⟨fun i => key _ _ ?_, fun i => key _ _ ?_⟩⟩
    · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
    · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _
  have m₀ : k * n ≠ 0 := mul_ne_zero X.ne_zero n₀
  have m₁ : 2 * (k * n) ≠ 0 := mul_ne_zero two_ne_zero m₀
  obtain ⟨a', h⟩ := exists_finite_congruence_representatives_1 (X := X) σ m₁ a
  have h₁ := TranslatedFrame.integral_condition_of_dvd m₁ (one_dvd _) h
  rw [TranslatedFrame, Nat.cast_one, inv_one, one_smul, one_smul, ha] at h₁
  obtain ⟨l, hl, rfl⟩ : ∃ l ∈ X.lattice, a' = a + l :=
    ⟨_, QuotientAddGroup.eq.1 h₁, (add_neg_cancel_left _ _).symm⟩
  refine ⟨(complex_phase ((q : ℝ) * real_pairing (geometric_differential l) (geometric_differential a)))⁻¹,
    inv_ne_zero (complex_phase_ne_zero _), fun F F' h' c => ?_⟩
  have e : geometric_differential (a + l) = geometric_differential a + geometric_differential l := by ext <;> simp [geometric_differential]
  rw [action_apply_reindexed h' c m₀ (mul_smul k n a ▸ X.exponent _ hn) h, e,
    ← congrFun (h'.2 l hl) (geometric_differential a), stable_of_integral_pairing,
    inv_mul_cancel_left₀ (complex_phase_ne_zero _)]

theorem ComplexTorusAction.exists_bounded_phased_congruence_family (X : ComplexTorusAction g k ⊤) (N₀ : N ≠ 0) (hN : Even N) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (i : L →+* ℂ),
      finrank ℚ L ≤ integral_degree_bound_7 g k N ∧ Nonempty (X.GaloisThetaForms N i) := by
  obtain ⟨H, _, H₀, H₁, fix⟩ := X.exists_planar_distance_representation (n := 2 * (N ^ 2 * k ^ 2) ^ 2) (by
    have := X.ne_zero; positivity)
  obtain ⟨L, _, _, G, i, d, mem, ext⟩ := exists_field_of_fixed_elements H H₀
  obtain ⟨ρ, hρ, -⟩ := X.exists_equivariant_period_action N₀ hN
  obtain ⟨σ, σ₁, hσ⟩ : ∃ σ : (L ≃ₐ[ℚ] L) → (⊤ : Subgroup (RingAut ℂ)), σ 1 = 1 ∧ ∀ s x,
    (σ s).1 (i x) = i (s x) := by
    classical
    choose σ hσ using ext
    refine ⟨fun s => if s = 1 then 1 else ⟨σ s, trivial⟩, by simp, fun s x => ?_⟩
    beta_reduce
    split_ifs with h
    exacts [h ▸ rfl, hσ s x]
  have dual (b : paired_residue_indices (Fin g) N) : subgroup_level_condition X.lattice N (matrix_parameter_of_residues b) :=
    fun l hl => by
    obtain ⟨z, hz⟩ := lattice_pairing_integral_1 (nsmul_residue_mem_lattice N₀ b) (X.le hl)
    exact ⟨z, by
      rw [← hz, matrix_parameter_pairing, matrix_parameter_pairing, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
        smul_dotProduct, ← smul_sub, nsmul_eq_mul]⟩
  let x (b : paired_residue_indices (Fin g) N) : theta_function_space X.Ω X.lattice (N ^ 2) :=
    ⟨_, period_condition_torsion_translate hN (dual b)⟩
  refine ⟨L, _, _, G, i, d.trans H₁, ⟨⟨fun s b => (ρ (σ s) (x b)).1, fun s b => (ρ (σ s) (x b)).2,
    fun b a => ?_,
    fun a ha => ?_⟩⟩⟩
  · have e : geometric_differential (matrix_parameter_of_residues b) = residue_period_coordinates b := by
      ext <;> simp [geometric_differential, matrix_parameter_of_residues, residue_period_coordinates]
    rw [σ₁, map_one]
    simp [x, exists_torsion_scalar_translate, stable_of_integral_pairing, exi_109, valuation_comparison_of_linear_forms, period_coordinate_none_1 X.exi_130.1, e]
  have scale : ∀ τ ∈ H, ∃ c : ℂ, ∀ b, τ ((x b).1 (geometric_differential a)) = c * (x b).1 (geometric_differential a) :=
    fun τ hτ => by
    obtain ⟨e, -, he⟩ := even_torsion_translate_relation N₀ hN (fix τ hτ)
    obtain ⟨c, -, hc⟩ := exists_upper_triangular_factor (N ^ 2) (ha ⟨τ, trivial⟩)
    refine ⟨c * e, fun b => ?_⟩
    exact (hc _ _ (Submodule.smul_mem _ e (x b).2) (he _ (dual b))).trans (mul_assoc _ _ _).symm
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ b, ∀ τ ∈ H,
    τ ((x b).1 (geometric_differential a) / κ) = (x b).1 (geometric_differential a) / κ := by
    by_cases z : ∀ b, (x b).1 (geometric_differential a) = 0
    · exact ⟨1, one_ne_zero, fun b τ _ => by rw [z, zero_div, map_zero]⟩
    obtain ⟨b₀, h₀⟩ := not_forall.1 z
    refine ⟨_, h₀, fun b τ hτ => ?_⟩
    obtain ⟨c, hc⟩ := scale τ hτ
    rw [map_div₀, hc, hc, mul_div_mul_left _ _ (left_ne_zero_of_mul (hc b₀ ▸ (map_ne_zero τ).2 h₀))]
  choose p hp using fun b => mem _ (hκ b)
  refine ⟨p, fun s => ?_⟩
  obtain ⟨c, c₀, hc⟩ := exists_upper_triangular_factor (N ^ 2) (ha (σ s))
  refine ⟨(σ s).1 κ / c, div_ne_zero ((map_ne_zero _).2 infinite_place_bounds_1) c₀, funext fun b => ?_⟩
  have k₀ := (map_ne_zero (σ s).1).2 infinite_place_bounds_1
  simp only [Pi.smul_apply, Function.comp, smul_eq_mul]
  rw [← hσ, hp, map_div₀, hc _ _ (ρ (σ s) (x b)).2 (hρ _ _)]
  field_simp

end NumberFieldEmbeddings_1

end
