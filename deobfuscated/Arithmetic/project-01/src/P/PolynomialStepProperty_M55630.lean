module
public import P.OneMemWeightFiltrationZero_M05811

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial w_arith.exists_symplectic_action_with_shift.DifferentialExactness w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.exists_symplectic_action_with_shift.Core (MonicPlaneModel)
open Fintype (card)
open w_arith.V.CoprimeSumHypotheses.mv_polynomial_criterion_2

section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def reindex_polynomial_variables {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : Pol_101 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1) :
    Pol_101 K fun _ : PolynomialVariable ι r' r => m + 1 :=
  C c * X ⟨(.inr none, 0), Nat.succ_pos m⟩ ^ a *
    (∏ j, X ⟨(.inr (some j), 0), Nat.succ_pos m⟩ ^ b j) *
    rename (fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩) R₀

private lemma var_pow_mem_weight_filtration {ι : Type} {K : Type} [Field K] (v : RelationTerm fun _ : ι => m + 1)
    (wed_100 : v.1.2 = 0) (a : ℕ) :
    (X v : Pol_101 K fun _ : ι => m + 1) ^ a ∈ weight_filtration_1 p _ K 1 ((a : ℝ) / (p : ℝ) ^ m) := by
  rw [mem_iff_support_weight_le]
  intro s hs
  rw [X_pow_eq_monomial] at hs
  have hs' := support_monomial_subset hs
  rw [Finset.mem_singleton] at hs'
  subst hs'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  change (Finsupp.weight fun w : RelationTerm (fun _ : ι => m + 1) => (1 : ι → ℝ) w.1.1 * exists_monic_division_degree_bound p w)
    (Finsupp.single v a) ≤ _
  erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp only [exists_monic_division_degree_bound, wed_100, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)

private lemma prod_pow_mem_weight_filtration_2 {ι κ : Type} {K : Type} [Field K] (v : κ → RelationTerm fun _ : ι => m + 1)
    (wed_100 : ∀ j, (v j).1.2 = 0) (b : κ → ℕ) (s : Finset κ) :
    (∏ j ∈ s, (X (v j) : Pol_101 K fun _ : ι => m + 1) ^ b j) ∈
      weight_filtration_1 p _ K 1 (((∑ j ∈ s, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [mem_iff_support_weight_le]
    intro a ha
    simp only [Finset.prod_empty] at ha
    rw [show (1 : Pol_101 K fun _ : ι => m + 1) = monomial 0 1 from rfl] at ha
    have := support_monomial_subset ha
    rw [Finset.mem_singleton] at this
    subst this
    simp [finrank_adjoin_le_card_of_galois_labels]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have := mul_mem_weight_filtration_add_2 (var_pow_mem_weight_filtration (p := p) (K := K) (v j) (wed_100 j) (b j)) ih
    have key : ((b j + ∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m =
        (b j : ℝ) / (p : ℝ) ^ m + ((∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m := by
      push_cast
      ring
    rw [key]
    exact this

private lemma rename_mem_weight_filtration_of_injective {ι ζ : Type} {K : Type} [Field K] (g : ι → ζ) (hg : Function.Injective g)
    {γ : ℝ} {R : Pol_101 K fun _ : ι => m + 1} (hR : R ∈ weight_filtration_1 p _ K 1 γ) :
    (rename (fun v : RelationTerm (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      RelationTerm fun _ : ζ => m + 1)) R : Pol_101 K fun _ : ζ => m + 1) ∈ weight_filtration_1 p (fun _ : ζ => m + 1) K 1 γ := by
  classical
  have hR' := mem_iff_support_weight_le.1 hR
  refine mem_iff_support_weight_le.2 ?_
  have hinj : Function.Injective (fun v : RelationTerm (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      RelationTerm fun _ : ζ => m + 1)) := by
    rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨b, j⟩, hb⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    rw [hg h1]
  intro a ha
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ((support_rename_of_injective hinj).le ha)
  refine le_of_eq_of_le ?_ (hR' a' ha')
  simp only [finrank_adjoin_le_card_of_galois_labels]
  erw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  rfl

private lemma weight_filtration_degree_bound {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ)
    (b : Fin r → ℕ) (R₀ : Pol_101 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    {γ : ℝ} (hR : R₀ ∈ weight_filtration_1 p _ K 1 γ) :
    reindex_polynomial_variables (m := m) c a b R₀ ∈ weight_filtration_1 p _ K 1 (γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  have hC : (C c : Pol_101 K fun _ : PolynomialVariable ι r' r => m + 1) ∈ weight_filtration_1 p _ K 1 0 := by
    rw [mem_iff_support_weight_le]
    intro s hs
    rw [C_apply] at hs
    have := support_monomial_subset hs
    rw [Finset.mem_singleton] at this
    subst this
    simp [finrank_adjoin_le_card_of_galois_labels]
  have h1 := mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 hC (var_pow_mem_weight_filtration (p := p) (K := K)
    (⟨(.inr none, 0), Nat.succ_pos m⟩ : RelationTerm fun _ : PolynomialVariable ι r' r => m + 1) rfl a))
    (prod_pow_mem_weight_filtration_2 (p := p) (K := K) (fun j => (⟨(.inr (some j), 0), Nat.succ_pos m⟩ :
      RelationTerm fun _ : PolynomialVariable ι r' r => m + 1)) (fun _ => rfl) b Finset.univ))
    (rename_mem_weight_filtration_of_injective (p := p) (K := K) Sum.inl Sum.inl_injective hR)
  have key : γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m =
      0 + (a : ℝ) / (p : ℝ) ^ m + ((∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m + γ := by
    push_cast
    ring
  rw [key]
  exact h1

omit [Fact p.Prime] in
private lemma witt_coordinate_lift_eval {ι : Type} {r' r : ℕ} {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : Pol_101 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    (z : WittCoordinateLift p (PolynomialVariable ι r' r) S) :
    ev K _ z (reindex_polynomial_variables (m := m) c a b R₀) = algebraMap K S c * (z (.inr none)).coeff 0 ^ a *
      (∏ j, (z (.inr (some j))).coeff 0 ^ b j) * ev K _ (fun v => z (.inl v)) R₀ := by
  unfold reindex_polynomial_variables
  rw [map_mul, map_mul, map_mul, map_pow, map_prod]
  congr 1
  · congr 1
    · congr 1
      · exact (ev K _ z).commutes c
      · congr 1
        exact Ari_102.Pri_101.PolynomialElimination_2.ev_variable z _
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow]
      congr 1
      exact Ari_102.Pri_101.PolynomialElimination_2.ev_variable z _
  · exact aeval_rename _ _ _

private lemma mem_weight_filtration_of_le_5 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ}
    {R : Pol_101 K dep} (h : R ∈ weight_filtration_1 p dep K ω γ) (hγ : γ ≤ γ') : R ∈ weight_filtration_1 p dep K ω γ' := by
  rw [mem_iff_support_weight_le] at h ⊢
  exact fun a ha => (h a ha).trans hγ

private lemma orbit_separation_identity {F : Type} [Field F] {lift_residue_array b U E h_arg_8277 n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power X scaled_corrections_mem_valuation_subring BinaryPolynomial_1 finite_place_chordal_distance_properties is_analytic_over ThetaOrbitSeparation : F}
    (hR : U * (ThetaOrbitSeparation * lift_residue_array) = X * is_analytic_over) (hMp : ThetaOrbitSeparation * finite_place_chordal_distance_properties = E * power_growth_estimate_of_le_pow) (h_loc_4913 : E * h_arg_8277 = 1)
    (h12 : n1 * power_growth_estimate_of_le_pow = polynomial_bound_by_sixth_power) (hP : scaled_corrections_mem_valuation_subring * BinaryPolynomial_1 = finite_place_chordal_distance_properties) (hβ : b * polynomial_bound_by_sixth_power * U = X * BinaryPolynomial_1)
    (eva_108 : U * E * power_growth_estimate_of_le_pow * BinaryPolynomial_1 ≠ 0) : lift_residue_array = b * (h_arg_8277 * n1 * scaled_corrections_mem_valuation_subring * is_analytic_over) := by
  apply mul_left_cancel₀ eva_108
  linear_combination (-(U * BinaryPolynomial_1 * lift_residue_array)) * hMp + (BinaryPolynomial_1 * finite_place_chordal_distance_properties) * hR -
    (U * power_growth_estimate_of_le_pow * n1 * scaled_corrections_mem_valuation_subring * BinaryPolynomial_1 * b * is_analytic_over) * h_loc_4913 - (U * b * is_analytic_over * scaled_corrections_mem_valuation_subring * BinaryPolynomial_1) * h12 -
    (U * b * is_analytic_over * polynomial_bound_by_sixth_power) * hP - (finite_place_chordal_distance_properties * is_analytic_over) * hβ

end Section

private lemma sum_mul_div_factor {ι F : Type} [Fintype ι] [Field F] (X E P : F) (f g : ι → F) :
    ∑ i, X * f i * (E * g i / P) = X * E / P * ∑ i, f i * g i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem polynomial_step_property : polynomial_criterion_of_specialization_and_lift := by
  intro hInv hNO h_loc_1905 h_loc_12429 p _ m K Ω σ κ _ _ _ _ _ _ _ r' r D W l' ρ Q x A ν hQ hρ h_loc_2086 hx exists_bounded_automorphy_factor_1 hν
    hlo_136 θ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨h_ne_zero_368, h_arg_14833, h_le_5864, h_loc_21966⟩ := hQ
  have hpos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨w, hw, hP⟩ := shift_frame_bounds_nonzero x Q h_ne_zero_368
  have hT := witt_lift_evaluation_formula hInv Q x A ν w hx hw exists_bounded_automorphy_factor_1 hlo_136 hP
  set T := polynomial_expression_bound_map_of_monomials p m (witt_coordinate_array_1 x ν) (weighted_sum_on_count_fibre p m w (shift p m x Q)) with h_arg_14208
  obtain ⟨I, hI, h_loc_16466⟩ := T.support.exists_max_image
    (fun I => toLex (fun i => exists_ring_maps_with_nilpotent_images p I (finSumFinEquiv.symm i)))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hT))
  have hbound : ∀ (U : Finset (Fin r' ⊕ Fin r)) (V : Finset (σ ⊕ Fin r)),
      (∀ l k, k ∈ U → witt_coordinate_array_1 x ν l k ≠ 0 → l ∈ V) →
      ∑ k ∈ U, exists_ring_maps_with_nilpotent_images p I k ≤ ∑ _l ∈ V, (D + 1) * p ^ m := by
    intro U V hUV
    obtain ⟨b, hb, hle⟩ := linear_substitution_support _ _ U V hUV I hI
    have hb' : b ∈ (shift p m x Q).support := by
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      unfold weighted_sum_on_count_fibre at hb
      rw [coeff_weightedHomogeneousComponent] at hb
      split_ifs at hb with h
      · exact hb
      · exact absurd rfl hb
    obtain ⟨c, hc, hcle⟩ := valuation_refinement_mono x Q b hb'
    exact hle.trans (Finset.sum_le_sum fun l _ => (hcle l).trans (h_arg_14833 c hc l))
  have hper : ∀ k : Fin r, exists_ring_maps_with_nilpotent_images p I (.inr k) ≤ (D + 1) * p ^ m := by
    intro k
    have := hbound {.inr k} {.inr k} (by
      intro l k' hk' eva_108
      simp only [Finset.mem_singleton] at hk' ⊢
      subst hk'
      by_contra hl
      exact eva_108 (by simp [witt_coordinate_array_1, hl]))
    simpa using this
  have h_le_3987 : ∑ i, exists_ring_maps_with_nilpotent_images p I i ≤ θ * p ^ m := by
    have := hbound Finset.univ Finset.univ (by simp)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    calc _ ≤ _ := this
      _ = θ * p ^ m := by simp only [θ]; ring
  have htan : ∀ i a, ∑ l, (witt_vector_mv_polynomial_eval p K x (pderiv l (ρ i))).coeff 0 *
      ((x l).coeff 0 * (ν (l, a)).coeff 0) = 0 := by
    intro i a
    rw [← hν i a]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [WittVector.mul_coeff_zero]
    ring
  have h_loc_4554 := hNO p m (l' + (r - 1) * (D + 1)) K Ω σ (Fin r) (Fin r') ρ Q x
    (fun l a => (x l).coeff 0 * (ν (l, a)).coeff 0) (fun k => (x (.inr k)).coeff 0) w h_le_5864
    (fun i j _ => by rw [hρ i]) h_loc_2086 htan hw I hI
  have hei_109 : ∀ j : Fin r, l' * p ^ m ≤ exists_ring_maps_with_nilpotent_images p I (.inr j) := by
    intro j
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => exists_ring_maps_with_nilpotent_images p I (.inr k))
      (Finset.mem_univ j)
    have h_mem_588 : ∑ k ∈ Finset.univ.erase j, exists_ring_maps_with_nilpotent_images p I (.inr k) ≤ (r - 1) * ((D + 1) * p ^ m) := by
      calc _ ≤ ∑ _k ∈ Finset.univ.erase j, (D + 1) * p ^ m := Finset.sum_le_sum fun k _ => hper k
        _ = _ := by simp [Finset.card_erase_of_mem]
    have h1 : (l' + (r - 1) * (D + 1)) * p ^ m = l' * p ^ m + (r - 1) * ((D + 1) * p ^ m) := by
      ring
    omega
  have h_le_8212 : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ θ := by
    rw [mv_polynomial_criterion_2.adjoint_weight_one_eq_sum, div_le_iff₀ hpos]
    exact_mod_cast h_le_3987
  refine ⟨doubled_polynomial_atlas (p := p) (m := m) K σ r' r w Q I, witt_exponent_degree_bound D w Q h_arg_14833 I, ?_, ?_⟩
  · rw [witt_coordinate_lift_identity]
    exact MvPolynomial.mem_support_iff.1 hI
  intro e ε N e₀ h_arg_4222 he₀
  obtain ⟨R₀, hR₀, h_loc_22446⟩ := h_loc_12429 p m K (σ ⊕ Fin r) (Fin r' ⊕ Fin r) Q D
    (5 * W + D + 3 * ∑ l, (e l).natAbs) θ e ε N I (h_loc_21966 e ε N h_arg_4222) h_le_8212
  refine ⟨reindex_polynomial_variables (m := m) ((e₀ : K)⁻¹ ^ (∑ i, exists_ring_maps_with_nilpotent_images p I i)) (θ * p ^ m - ∑ a, exists_ring_maps_with_nilpotent_images p I (.inl a))
    (fun j => exists_ring_maps_with_nilpotent_images p I (.inr j) - l' * p ^ m) R₀, ?_, ?_⟩
  · refine mem_weight_filtration_of_le_5 (weight_filtration_degree_bound _ _ _ R₀ hR₀) ?_
    have hab : θ * p ^ m - ∑ a, exists_ring_maps_with_nilpotent_images p I (.inl a) + ∑ j, (exists_ring_maps_with_nilpotent_images p I (.inr j) - l' * p ^ m) ≤
        2 * θ * p ^ m := by
      have h1 : ∑ j, (exists_ring_maps_with_nilpotent_images p I (.inr j) - l' * p ^ m) ≤ ∑ j, exists_ring_maps_with_nilpotent_images p I (.inr j) :=
        Finset.sum_le_sum fun j _ => Nat.sub_le _ _
      have h2 : ∑ j : Fin r, exists_ring_maps_with_nilpotent_images p I (.inr j) ≤ ∑ i, exists_ring_maps_with_nilpotent_images p I i := by
        rw [Fintype.sum_sum_type]
        exact Nat.le_add_left _ _
      have h3 := Nat.sub_le (θ * p ^ m) (∑ a, exists_ring_maps_with_nilpotent_images p I (.inl a))
      have h4 : 2 * θ * p ^ m = θ * p ^ m + θ * p ^ m := by ring
      omega
    have height_ratio_le : (((θ * p ^ m - ∑ a, exists_ring_maps_with_nilpotent_images p I (.inl a) +
        ∑ j, (exists_ring_maps_with_nilpotent_images p I (.inr j) - l' * p ^ m) : ℕ) : ℝ)) / (p : ℝ) ^ m ≤ 2 * θ := by
      rw [div_le_iff₀ hpos]
      exact_mod_cast (hab.trans_eq (by ring))
    push_cast at height_ratio_le ⊢
    linarith
  intro Ω' _ _ _ _ u' t u β y π x' hu hπ ht hxu hy valuation_test_element hβ
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap K Ω').injective p
  have hx' : ∀ l, (x' l).coeff 0 ≠ 0 := fun l => by
    simp only [x', WittCoordinateLift.map, WittVector.map_coeff]
    exact (map_ne_zero _).2 (hx l)
  have h_loc_20222 : shift p m x' Q = (shift p m x Q).map (algebraMap Ω Ω') := by
    have h := polynomial_hom_of_constants_and_variables (m := m) (IsScalarTower.toAlgHom K Ω Ω') x Q
    rw [IsScalarTower.coe_toAlgHom] at h
    exact h.symm
  have hw' : UniformSectionFrameBounds p m w (shift p m x' Q) := h_loc_20222 ▸ map_submodule_eq_sup_of_surjective _ hw
  have hwI := weighted_sum_support_weight (p := p) (m := m) (witt_coordinate_array_1 x ν) w _ I hI
  have hR := h_loc_22446 Ω' x' u' t u y w hx' hu ht hxu hy hw' hwI
  have hE : ((e₀ : Ω')) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff Ω' p]
    exact he₀
  obtain ⟨hA1, hA2⟩ := valuation_test_element
  choose point_pair_value h_loc_1002 using hA1
  choose exists_uniform_bound_of_bounded_displacement h_arg_2591 exists_alg_equiv_of_fixed_values h_arg_7051 h_loc_25153 h_arg_5778 using hA2
  set E : Ω' := (e₀ : Ω') with h_loc_18443
  set π₀ : Option (Fin r) → Ω' := fun o => (π o).coeff 0 with hπ₀
  let M : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → Ω' := fun b a =>
    Sum.elim (fun b' => Sum.elim (fun a' => if b' = a' then E * π₀ none else 0)
        (fun j => E * h_arg_2591 j b' / π₀ (some j)) a)
      (fun i => Sum.elim (fun _ => 0) (fun j => E * exists_alg_equiv_of_fixed_values j i / π₀ (some j)) a) b
  let pair_indexed_matrix : κ → Fin r' ⊕ Fin r → Ω' := fun k a =>
    Sum.elim (fun a' => E * point_pair_value a' k) (fun j => E * exists_uniform_bound_of_bounded_displacement j k / π₀ (some j)) a
  have hcol : (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) = fun l a =>
      (∑ b, algebraMap Ω Ω' (witt_coordinate_array_1 x ν l b) * M b a) +
        ∑ k, algebraMap Ω Ω' ((x l).coeff 0 * A l k) * pair_indexed_matrix k a := by
    funext l a
    have h_loc_18024 : (x' l).coeff 0 = algebraMap Ω Ω' ((x l).coeff 0) := by
      simp [x', WittCoordinateLift.map, WittVector.map_coeff]
    rcases a with a | j
    · have h := h_loc_1002 a l
      simp only at h
      have hY : (y (some l, .inl a)).coeff 0 + ↑(e l) * (y (none, .inl a)).coeff 0 / u.coeff 0 =
          E * (π₀ none * algebraMap Ω Ω' ((ν (l, a)).coeff 0) +
            ∑ k, algebraMap Ω Ω' (A l k) * point_pair_value a k) := by
        rw [← h]
        field_simp
      rw [h_loc_18024, hY]
      simp only [Fintype.sum_sum_type, witt_coordinate_array_1, M, pair_indexed_matrix, Sum.elim_inl, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        map_mul]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    · have h := h_arg_5778 j l
      simp only at h
      have h_ne_zero_755 : π₀ (some j) ≠ 0 := hπ (some j)
      have hY : (y (some l, .inr j)).coeff 0 + ↑(e l) * (y (none, .inr j)).coeff 0 / u.coeff 0 =
          E * (∑ k, algebraMap Ω Ω' (A l k) * exists_uniform_bound_of_bounded_displacement j k +
            ∑ a, algebraMap Ω Ω' ((ν (l, a)).coeff 0) * h_arg_2591 j a +
            Sum.elim (fun _ => 0) (exists_alg_equiv_of_fixed_values j) l) / π₀ (some j) := by
        rw [← h]
        field_simp
      rw [h_loc_18024, hY]
      rcases l with s | i0
      · simp [Fintype.sum_sum_type, witt_coordinate_array_1, M, pair_indexed_matrix]
        simp only [sum_mul_div_factor]
        ring
      · simp [Fintype.sum_sum_type, witt_coordinate_array_1, M, pair_indexed_matrix]
        simp only [apply_ite (algebraMap Ω Ω'), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, sum_mul_div_factor]
        ring
  have coefficient_linear_map_3 : polynomial_expression_bound_map_of_monomials p m (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) (weighted_sum_on_count_fibre p m w (shift p m x' Q)) =
      polynomial_expression_bound_map_of_monomials p m M (T.map (algebraMap Ω Ω')) := by
    rw [hcol, h_loc_20222, ← map_weighted_sum_on_count_fiber,
      hInv p m K Ω (σ ⊕ Fin r) κ (Fin r' ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw exists_bounded_automorphy_factor_1
        Ω' _ pair_indexed_matrix, h_arg_14208, map_fraction_generators, map_linear_fraction_generators]
  have hM : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → M i j = 0 := by
    rintro (i | i) (j | j) h <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
        Fin.val_castAdd, Fin.val_natAdd] at h
    · have hij : i ≠ j := fun hij => by subst hij; exact lt_irrefl _ h
      simp [M, hij]
    · exact absurd h (by have := i.isLt; omega)
    · simp [M]
    · simp [M, h_loc_25153 j i (by rw [Fin.lt_def]; omega)]
  have h_loc_16003 := lex_leading_term h_loc_1905 (T.map (algebraMap Ω Ω')) I M
    (fun I' h => h_loc_16466 I' (MvPolynomial.support_map_subset _ _ h)) hM
  rw [coefficient_linear_map_3, h_loc_16003, MvPolynomial.coeff_map] at hR
  have h_ne_zero_1056 := congrArg (fun z : WittVector p Ω' => z.coeff 0 ^ p ^ m) hβ
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow, map_prod] at h_ne_zero_1056
  rw [witt_coordinate_lift_identity, witt_coordinate_lift_eval]
  simp only [WittVector.constantCoeff_apply, mul_pow, ← pow_mul] at h_ne_zero_1056
  have uniformizer_ne_zero_1 : ∀ o, π₀ o ≠ 0 := hπ
  have h_le_951 : ∑ a, exists_ring_maps_with_nilpotent_images p I (.inl a) ≤ θ * p ^ m := by
    refine le_trans ?_ h_le_3987
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_right _ _
  have hMp : (∏ i, M i i ^ exists_ring_maps_with_nilpotent_images p I i) * ∏ j, π₀ (some j) ^ exists_ring_maps_with_nilpotent_images p I (.inr j) =
      E ^ (∑ i, exists_ring_maps_with_nilpotent_images p I i) * π₀ none ^ (∑ a, exists_ring_maps_with_nilpotent_images p I (.inl a)) := by
    rw [Fintype.prod_sum_type, Fintype.sum_sum_type, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∀ a : Fin r', M (.inl a) (.inl a) = E * π₀ none := fun a => by simp [M]
    have h2 : ∀ j : Fin r, M (.inr j) (.inr j) ^ exists_ring_maps_with_nilpotent_images p I (.inr j) * π₀ (some j) ^ exists_ring_maps_with_nilpotent_images p I (.inr j) =
        E ^ exists_ring_maps_with_nilpotent_images p I (.inr j) := fun j => by
      rw [← mul_pow]
      congr 1
      simp only [M, Sum.elim_inr, h_arg_7051, mul_one]
      field_simp [uniformizer_ne_zero_1 (some j)]
    simp only [h1, h2, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  refine orbit_separation_identity hR hMp (E := E ^ (∑ i, exists_ring_maps_with_nilpotent_images p I i)) ?_ (n1 := π₀ none ^ (θ * p ^ m -
    ∑ a, exists_ring_maps_with_nilpotent_images p I (.inl a))) (h12 := by rw [← pow_add, Nat.sub_add_cancel h_le_951]) ?_ h_ne_zero_1056 ?_
  · rw [map_pow, map_inv₀, map_intCast, ← mul_pow, mul_inv_cancel₀ hE, one_pow]
  · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    change (π (some j)).coeff 0 ^ (exists_ring_maps_with_nilpotent_images p I (.inr j) - l' * p ^ m) *
      (π (some j)).coeff 0 ^ (l' * p ^ m) =
      (π (some j)).coeff 0 ^ exists_ring_maps_with_nilpotent_images p I (.inr j)
    rw [← pow_add, Nat.sub_add_cancel (hei_109 j)]
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hE))
      (pow_ne_zero _ (uniformizer_ne_zero_1 none))) (pow_ne_zero _ ?_)
    exact Finset.prod_ne_zero_iff.2 fun j _ => uniformizer_ne_zero_1 (some j)


end w_arith.V.CoprimeSumHypotheses
