module
public import P.Value_M01369
public import P.SectionEvaluationFamily_M31654
public import P.PlaceSelectionHeightOfConstantValues_M41762
public import P.CoeffLeDegreeOfNonneg_M60464
public import P.AevalAevalMapAlgebraMap_M21692
public import P.NormalizedSectionMembership_M83127
public import P.LabelledFamilyValueTriple_M83537
public import P.RatCastMemValuationSubring_M22658
public import P.SmoothPlaneLocalEstimate_M93788

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

private def four_mul_succ_product_sub_one (r m : ℕ) : ℕ := 4 * (r * m + 1) - 1

private def ramification_genus_product_bound (g r m : ℕ) : ℕ := 3 * m + 2 + (8 * g - 8) * m * (r * m + 1)

private def degree_cutoff_1 (m : ℕ) : ℕ := 4 * m + 2

private def ramification_bound (r m e : ℕ) : ℕ := degree_cutoff_1 m + (e + 1) * four_mul_succ_product_sub_one r m

private def genus_ramification_bound (g r m e : ℕ) : ℕ := 4 * ramification_genus_product_bound g r m - degree_cutoff_1 m - ramification_bound r m e

private theorem ramification_bound_sum_eq_four_mul {g r m e : ℕ} (he : e < (8 * g - 8) * m) :
    4 * m + 4 ≤ genus_ramification_bound g r m e ∧
      genus_ramification_bound g r m e + degree_cutoff_1 m + ramification_bound r m e = 4 * ramification_genus_product_bound g r m := by
  unfold genus_ramification_bound ramification_bound degree_cutoff_1 ramification_genus_product_bound four_mul_succ_product_sub_one
  have h1 : (e + 1) * (4 * (r * m + 1) - 1) ≤ (8 * g - 8) * m * (4 * (r * m + 1) - 1) :=
    Nat.mul_le_mul_right _ he
  have h2 : 4 * ((8 * g - 8) * m * (r * m + 1)) =
      (8 * g - 8) * m * (4 * (r * m + 1) - 1) + (8 * g - 8) * m := by
    rw [show 4 * (r * m + 1) - 1 = 4 * (r * m) + 3 by omega]
    ring
  generalize (e + 1) * (4 * (r * m + 1) - 1) = a at h1 ⊢
  generalize (8 * g - 8) * m * (4 * (r * m + 1) - 1) = b at h1 h2 ⊢
  generalize (8 * g - 8) * m * (r * m + 1) = c at h2 ⊢
  omega

private abbrev indexed_lattice_family (g : ℕ) (Γ : Type) (r m : ℕ) : Type :=
  (Γ × Fin 3) ⊕ chart_finite_index g ⊕ (Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m))

private def component_bound {g : ℕ} {Γ : Type} {r m : ℕ} : indexed_lattice_family g Γ r m → ℕ
  | .inl _ => 4
  | .inr (.inl i) => i.1.1
  | .inr (.inr (.inl _)) => 40
  | .inr (.inr (.inr (.inl _))) => four_mul_succ_product_sub_one r m
  | .inr (.inr (.inr (.inr (.inl _)))) => 4 * ramification_genus_product_bound g r m
  | .inr (.inr (.inr (.inr (.inr (j, _, e))))) => ![degree_cutoff_1 m, ramification_bound r m e, genus_ramification_bound g r m e] j

private theorem arithmetic_parameter_pos {g : ℕ} {Γ : Type} {r m : ℕ} (t : indexed_lattice_family g Γ r m) : 0 < component_bound t := by
  rcases t with _ | i | _ | _ | _ | ⟨j, i, e⟩
  · simp [component_bound]
  · exact lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.1 i.1.2).1
  · simp [component_bound]
  · simp only [component_bound, four_mul_succ_product_sub_one]; omega
  · simp only [component_bound, ramification_genus_product_bound]; omega
  · have := (ramification_bound_sum_eq_four_mul (r := r) e.2).1
    fin_cases j <;> simp [component_bound, degree_cutoff_1, ramification_bound]
    omega

theorem exists_weighted_section_family {g : ℕ} (hg : 2 ≤ g) (Γ : Type) [Fintype Γ] (base : Fin 2 → Γ) (r m : ℕ) (hm : 0 < m) :
    ∃ (FilteredRationalSection : Type) (_ : Fintype FilteredRationalSection) (wt : FilteredRationalSection → ℕ) (local_factor_pos : ∀ t, 0 < wt t) (sec : Γ → Fin 3 → FilteredRationalSection)
      (weight_eq_four : ∀ c j, wt (sec c j) = 4) (inf : Fin 2 → FilteredRationalSection) (weight_infinity : ∀ j, wt (inf j) = 40)
      (β : PolynomialDegreeParameters ⟨g, hg, Γ, base, FilteredRationalSection, wt, local_factor_pos, sec, weight_eq_four, inf, weight_infinity⟩) (basis : chart_finite_index g → FilteredRationalSection)
      (weight_basis : ∀ i, wt (basis i) = i.1.1), β.r = r ∧ β.d = m ∧
        WeightedBasisData.SeparatedBasisData ⟨⟨g, hg, Γ, base, FilteredRationalSection, wt, local_factor_pos, sec, weight_eq_four, inf, weight_infinity⟩, β, basis, weight_basis⟩ := by
  classical
  let σ : ValuativeRankOneBounds := ⟨g, hg, Γ, base, indexed_lattice_family g Γ r m, component_bound, arithmetic_parameter_pos, fun c j => .inl (c, j),
    fun _ _ => rfl, fun j => .inr (.inr (.inl j)), fun _ => rfl⟩
  let β : PolynomialDegreeParameters σ :=
    { r := r, d := m, d_pos := hm, m := r * m + 1, M := ramification_genus_product_bound g r m
      eta := .inr (.inr (.inr (.inl ())))
      index_succ := by change four_mul_succ_product_sub_one r m + 1 = _; unfold four_mul_succ_product_sub_one; omega
      top := fun i e => .inr (.inr (.inr (.inr (.inr (0, i, e)))))
      bot := fun i e => .inr (.inr (.inr (.inr (.inr (1, i, e)))))
      eq_zero_of_weight_gt_bound := fun _ _ => rfl
      fifth_inclusion := fun i => .inr (.inr (.inr (.inr (.inl i))))
      pointwise_refl_eq := fun _ => rfl
      exceptional_index_injection := fun i e => .inr (.inr (.inr (.inr (.inr (2, i, e)))))
      index_bound_eq := fun _ e => (ramification_bound_sum_eq_four_mul e.2).2 }
  have aux : ∀ l, β.exceptional_coordinate_triple l = .inr (.inr l) := by
    rintro (_ | _ | _ | ⟨j, i, e⟩)
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl
  refine ⟨σ.FilteredRationalSection, σ.h_arg_9789, σ.wt, σ.local_factor_pos, σ.s, σ.weight_eq_four, σ.inf, σ.weight_infinity, β, fun i => .inr (.inl i), fun _ => rfl,
    rfl, rfl, ⟨⟨?_, fun _ _ => le_rfl, fun _ e => (ramification_bound_sum_eq_four_mul e.2).1⟩, ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact Nat.le_succ _
  · intro l l' h
    rw [aux, aux] at h
    exact Sum.inr_injective (Sum.inr_injective h)
  · intro c j l
    rw [aux]
    exact Sum.inr_ne_inl
  · rintro (⟨c, j⟩ | i) (⟨c', j'⟩ | i') h <;> simp_all [σ]
  · intro l i
    rw [aux]
    exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)

theorem ApproximateRootTranslations.exists_local_ball_pair {g d : ℕ} (hg : 2 ≤ g) {X : ApproximateRootTranslations g d} (hX : X.dedekind_uniform_bound (genus_dimension g)) {J : ℝ}
    {e : Fin (dimension_degree_bound g d) → X.K} (he : X.PrescribedLocalNorms J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) :
    ∃ la la' : FiniteSetWithZeroAndFinset g d, X.finite_ball_tower_compatibility e (X.place l hl) la la' ∧ (∃ G, X.labelled_polynomial_condition e la G) ∧
      ∃ G, X.labelled_polynomial_condition e la' G := by
  classical
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have hlo_168 := (X.place l hl).good
  have hme_113 : ∀ a, (X.place l hl).reduction.NormalizedSectionMembership X.F X.x (X.place l hl).coord 4 (e a) := fun a => by
    show e a ∈ X.dis_101 l hl 4
    rw [← he.valuation_eq_outside_set l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have hgen : ∀ f, (X.place l hl).reduction.NormalizedSectionMembership X.F X.x (X.place l hl).coord 4 f →
      ∃ c : Fin (dimension_degree_bound g d) → X.F, (∀ i, algebraMap X.F X.L (c i) ∈ (X.place l hl).reduction.W) ∧
        f = ∑ i, c i • e i := by
    intro f hf
    have hf' : f ∈ X.dis_101 l hl 4 := hf
    rw [← he.valuation_eq_outside_set l hl] at hf'
    obtain ⟨c, hc, rfl⟩ := hf'
    exact ⟨c, fun a => ((X.place l hl).liesOver _).2 (hc a), rfl⟩
  have hg2 : 2 ≤ prime_matrix_condition_of_siegel_geometry X.exists_seq_lift_with_algebraic_extension X.L := by rw [X.integral_basis_comparison]; exact hg
  have hlo_136 := hlo_168.normalized_section_generation hx hz (n := 4) (by norm_num) hg2 hme_113 hgen
  have hgb : prime_matrix_condition_of_siegel_geometry (X.place l hl).constant_field (X.place l hl).carrier_1 = g := hlo_168.integral_basis_comparison.symm.trans X.integral_basis_comparison
  have hA : (((4 : ℕ) : ℤ) • relative_derivation_at (X.place l hl).constant_field
      ((X.place l hl).reduction.exists_surjective_residue_map_1 (algebraMap X.K X.L (X.place l hl).coord))).degree = (8 * g - 8 : ℕ) := by
    have hd := (derivation_dimension_eq hz.residue_valuation_bound).1
    rw [hgb] at hd
    rw [map_zsmul, hd, smul_eq_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hg' : 2 * prime_matrix_condition_of_siegel_geometry (X.place l hl).constant_field (X.place l hl).carrier_1 + 1 ≤ 8 * g - 8 := by rw [hgb]; omega
  obtain ⟨la, la', G, G', hG, hG', -, h_cont_47, -⟩ :=
    exists_smooth_plane_presentations hA hg' (ApproximateRootTranslations.polynomial_ring_condition_at_good_place hX hl) le_rfl hlo_136
  exact ⟨la, la', ⟨_, G, G', fun _ => rfl, hG, hG', h_cont_47⟩,
    ApproximateRootTranslations.smooth_plane_local_estimate he hl hG, ApproximateRootTranslations.smooth_plane_local_estimate he hl hG'⟩

theorem period_bound_of_separated_basis {g d : ℕ} (hg : 2 ≤ g) {δ : ℝ}
    (h : ∀ (s : WeightedBasisData), s.σ.g = g → s.SeparatedBasisData → ∀ (Ω : Type) (V : WeightedTranslationFamily s d Ω),
      ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o → (V.X o).period_subring_compatibility (δ * V.J o))
    {Ω : Type} (X : Ω → ApproximateRootTranslations g d) (J : Ω → ℝ) (e : ∀ o, Fin (dimension_degree_bound g d) → (X o).K)
    (hX : ∀ o, (X o).dedekind_uniform_bound (genus_dimension g)) (blo_104 : ∀ o, (X o).size ≤ J o) (he : ∀ o, (X o).PrescribedLocalNorms (J o) (e o)) :
    ∃ ρ > (0 : ℝ), ∀ o, (X o).size ≤ ρ * J o → (X o).period_subring_compatibility (δ * J o) := by
  classical
  have h_loc_16021 : ∀ o, 0 ≤ J o := fun o => zero_le_one.trans ((X o).one_le_prod_max_abs_1.trans (blo_104 o))
  have hcov : ∀ o, ∃ (la la' : FiniteSetWithZeroAndFinset g d) (G G' : (X o).F[X][Y]), (X o).labelled_polynomial_condition (e o) la G ∧
      (X o).labelled_polynomial_condition (e o) la' G' ∧ (X o).field_coordinate_relations (e o) la la' G G' ∧
      ∀ P : PadicComplexValuation (X o).exists_seq_lift_with_algebraic_extension (X o).L,
        P.valuation_pow_degree_le_of_total_degree_le (algebraMap (X o).K (X o).L (monomial_triple (e o) la 0)) + (X o).polarization_single_add_sub P ≤ 1 :=
    fun o => ApproximateRootTranslations.exists_related_labelled_polynomials hg le_rfl (he o).span_eq
  choose la la' G G' hG hG' hC hS using hcov
  let γ : Ω → Fin 2 ⊕ FiniteSetWithZeroAndFinset g d → FiniteSetWithZeroAndFinset g d := fun o => Sum.elim ![la o, la' o]
    fun ga => if ∃ G, (X o).labelled_polynomial_condition (e o) ga G then ga else la o
  have hγ : ∀ o c, ∃ G, (X o).labelled_polynomial_condition (e o) (γ o c) G := by
    intro o c
    rcases c with b | ga
    · fin_cases b
      · exact ⟨_, hG o⟩
      · exact ⟨_, hG' o⟩
    · by_cases h : ∃ G, (X o).labelled_polynomial_condition (e o) ga G
      · simp [γ, h]
      · simpa [γ, h] using (⟨_, hG o⟩ : ∃ G, (X o).labelled_polynomial_condition (e o) (la o) G)
  let derivation_bound_of_polynomial_system : ∀ o, Fin (2 * (8 * g - 8) ^ 2 + 2) → (X o).F := fun o =>
    Fin.append (recursive_matrix_polynomial_data (2 * (8 * g - 8) ^ 2)
      (indexed_polynomial_transform (2 * (8 * g - 8) ^ 2) (outer_coeff (8 * g - 8) (G o)))) ![0, 1]
  let key : Ω → (Fin 2 ⊕ FiniteSetWithZeroAndFinset g d → FiniteSetWithZeroAndFinset g d) ×
      (Fin (2 * (8 * g - 8) ^ 2 + 2) → Fin (2 * (8 * g - 8) ^ 2 + 2) → Prop) :=
    fun o => (γ o, fun i j => derivation_bound_of_polynomial_system o i = derivation_bound_of_polynomial_system o j)
  refine exists_uniform_radius_of_fiberwise key (P := fun ρ o => (X o).size ≤ ρ * J o → (X o).period_subring_compatibility (δ * J o))
    (fun ρ ρ' o _ hle hP hs => hP (hs.trans (mul_le_mul_of_nonneg_right hle (h_loc_16021 o)))) ?_
  rintro ⟨γ₀, exists_bounded_span_witness⟩
  by_cases eva_108 : ∃ o, key o = (γ₀, exists_bounded_span_witness)
  swap
  · exact ⟨1, one_pos, fun o ho => (eva_108 ⟨o, ho⟩).elim⟩
  obtain ⟨h_loc_18639, h_loc_21922⟩ := eva_108
  obtain ⟨r, first, h_loc_15793⟩ := exists_distinct_representatives exists_bounded_span_witness
  have h_loc_21570 : ∀ o, key o = (γ₀, exists_bounded_span_witness) → γ o = γ₀ := fun o ho => congrArg Prod.fst ho
  have hpat : ∀ o, key o = (γ₀, exists_bounded_span_witness) → ∀ i j, exists_bounded_span_witness i j ↔ derivation_bound_of_polynomial_system o i = derivation_bound_of_polynomial_system o j := fun o ho i j => by
    have h2 := congrArg Prod.snd ho
    simp only [key] at h2
    rw [← h2]
  have rea_104 : 2 ≤ r := by
    obtain ⟨-, szp_100⟩ := h_loc_15793 _ (derivation_bound_of_polynomial_system h_loc_18639) (hpat h_loc_18639 h_loc_21922)
    obtain ⟨k₀, hk₀⟩ := szp_100 (Fin.natAdd _ 0)
    obtain ⟨k₁, hk₁⟩ := szp_100 (Fin.natAdd _ 1)
    have hk : k₀ ≠ k₁ := fun h => by
      rw [h, hk₁] at hk₀
      simp [derivation_bound_of_polynomial_system] at hk₀
    by_contra hlt
    exact hk (Fin.ext (by have := k₀.2; have := k₁.2; omega))
  obtain ⟨FilteredRationalSection, _, wt, local_factor_pos, sec, weight_eq_four, inf, weight_infinity, β, basis, weight_basis, h_loc_20098, h_loc_17078, hme_109⟩ :=
    exists_weighted_section_family hg (Fin 2 ⊕ FiniteSetWithZeroAndFinset g d) Sum.inl r (2 * (8 * g - 8) ^ 2).factorial (Nat.factorial_pos _)
  let s : WeightedBasisData := ⟨⟨g, hg, Fin 2 ⊕ FiniteSetWithZeroAndFinset g d, Sum.inl, FilteredRationalSection, wt, local_factor_pos, sec, weight_eq_four, inf, weight_infinity⟩, β, basis,
    weight_basis⟩
  have h_loc_84 : ∀ o : {o // key o = (γ₀, exists_bounded_span_witness)}, ∃ C : LocalPolynomialData (s := s) γ₀ (X o.1) (e o.1),
      C.π = recursive_polynomial_comp (2 * (8 * g - 8) ^ 2) (indexed_polynomial_transform (2 * (8 * g - 8) ^ 2) (outer_coeff (8 * g - 8) (G o.1))) ∧
        C.a = fun k => derivation_bound_of_polynomial_system o.1 (first (Fin.cast h_loc_20098 k)) := by
    rintro ⟨o, ho⟩
    obtain ⟨hinj, szp_100⟩ := h_loc_15793 _ (derivation_bound_of_polynomial_system o) (hpat o ho)
    suffices H : ∀ γ', γ o = γ' → ∃ C : LocalPolynomialData (s := s) γ' (X o) (e o),
        C.π = recursive_polynomial_comp (2 * (8 * g - 8) ^ 2) (indexed_polynomial_transform (2 * (8 * g - 8) ^ 2) (outer_coeff (8 * g - 8) (G o))) ∧
          C.a = fun k => derivation_bound_of_polynomial_system o (first (Fin.cast h_loc_20098 k)) from H γ₀ (h_loc_21570 o ho)
    rintro _ rfl
    refine ApproximateRootTranslations.compare_labelled_polynomials (s := s) (γ o) (hγ o) (hG o) (hG' o) (hC o) (hS o) h_loc_17078 (h_loc_20098 ▸ rea_104)
      (hinj.comp (Fin.cast_injective h_loc_20098)) (fun i => ?_) (fun l hl => ?_)
    · obtain ⟨k, hk⟩ := szp_100 (Fin.castAdd 2 i)
      refine ⟨Fin.cast h_loc_20098.symm k, ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [hk]
      exact Fin.append_left _ _ i
    · obtain ⟨l₁, l₂, hfp, h₁, h₂⟩ := ApproximateRootTranslations.exists_local_ball_pair hg (hX o) (he o) hl
      refine ⟨Sum.inr l₁, Sum.inr l₂, ?_⟩
      simpa [γ, h₁, h₂] using hfp
  choose C h_loc_722 h_mem_1968 using h_loc_84
  obtain ⟨minpoly_estimate, -, -, h_loc_1919⟩ := exists_labelled_polynomial_1 (X := fun o : {o // key o = (γ₀, exists_bounded_span_witness)} => X o.1)
    (J := fun o => J o.1) (e := fun o => e o.1) (la := γ₀ (Sum.inl 0)) hg (fun o => (he o.1).toBoundedSectionGenerators)
    (fun o => by have h := hγ o.1 (Sum.inl 0); rw [h_loc_21570 o.1 o.2] at h; exact h)
  have h_le_351 : ∀ o : {o // key o = (γ₀, exists_bounded_span_witness)}, G o.1 = minpoly_estimate.map (mapRingHom (compatible_sections_subring.value_1 o)) := fun o => by
    have h' : (X o.1).labelled_polynomial_condition (e o.1) (γ o.1 (Sum.inl 0)) (G o.1) := hG o.1
    rw [h_loc_21570 o.1 o.2] at h'
    exact h'.coordinate_data_of_field_condition.plane_interpolation_bound (h_loc_1919 o).coordinate_data_of_field_condition
  have hBc : ∀ i, (fun o : {o // key o = (γ₀, exists_bounded_span_witness)} =>
      (indexed_polynomial_transform (2 * (8 * g - 8) ^ 2) (outer_coeff (8 * g - 8) (G o.1))).coeff i) ∈
        compatible_sections_subring (fun o : {o // key o = (γ₀, exists_bounded_span_witness)} => (X o.1).F) (fun o => J o.1) := fun i => by
    convert compatible_sections_subring.transform_coeff_mem (outer_coeff (8 * g - 8) minpoly_estimate) (2 * (8 * g - 8) ^ 2) i using 1
    funext o
    rw [h_le_351 o, outer_coeff_map]
  obtain ⟨h_arg_2151, hvb⟩ := compatible_sections_subring.recursive_coeff_mem
    (fun o : {o // key o = (γ₀, exists_bounded_span_witness)} => indexed_polynomial_transform (2 * (8 * g - 8) ^ 2) (outer_coeff (8 * g - 8) (G o.1)))
    (fun o => ((hG o.1).transformed_outer_coeff_nat_degree hg).1) (fun o => ((hG o.1).transformed_outer_coeff_nat_degree hg).2) hBc
  let V : WeightedTranslationFamily s d {o // key o = (γ₀, exists_bounded_span_witness)} :=
    { eq_zero_of_grid_vanishing := γ₀
      X := fun o => X o.1
      J := fun o => J o.1
      e := fun o => e o.1
      C := C
      size_le := fun o => blo_104 o.1
      admissible := fun o => he o.1
      pow_mul_aeval_mem_graded := fun i => by
        have h : (fun o => (C o).π.coeff i) = fun o : {o // key o = (γ₀, exists_bounded_span_witness)} =>
            (recursive_polynomial_comp (2 * (8 * g - 8) ^ 2) (indexed_polynomial_transform (2 * (8 * g - 8) ^ 2) (outer_coeff (8 * g - 8) (G o.1)))).coeff i :=
          funext fun o => by rw [h_loc_722 o]
        rw [h]
        exact h_arg_2151 i
      weighted_phase_mem := fun k => by
        have h : (fun o => (C o).a k) = fun o : {o // key o = (γ₀, exists_bounded_span_witness)} => derivation_bound_of_polynomial_system o.1 (first (Fin.cast h_loc_20098 k)) :=
          funext fun o => by rw [h_mem_1968 o]
        rw [h]
        generalize first (Fin.cast h_loc_20098 k) = j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simpa [derivation_bound_of_polynomial_system] using hvb i
        · fin_cases i
          · show (fun o : {o // key o = (γ₀, exists_bounded_span_witness)} => derivation_bound_of_polynomial_system o.1 (Fin.natAdd _ 0)) ∈ _
            rw [show (fun o : {o // key o = (γ₀, exists_bounded_span_witness)} => derivation_bound_of_polynomial_system o.1 (Fin.natAdd _ 0)) = 0 from
              funext fun o => by simp [derivation_bound_of_polynomial_system]]
            exact zero_mem _
          · show (fun o : {o // key o = (γ₀, exists_bounded_span_witness)} => derivation_bound_of_polynomial_system o.1 (Fin.natAdd _ 1)) ∈ _
            rw [show (fun o : {o // key o = (γ₀, exists_bounded_span_witness)} => derivation_bound_of_polynomial_system o.1 (Fin.natAdd _ 1)) = 1 from
              funext fun o => by simp [derivation_bound_of_polynomial_system]]
            exact one_mem _ }
  obtain ⟨ρ, hρ, hV⟩ := h s rfl hme_109 _ V
  exact ⟨ρ, hρ, fun o ho => hV ⟨o, ho⟩⟩

end w_arith.scalar_extension_condition_1
