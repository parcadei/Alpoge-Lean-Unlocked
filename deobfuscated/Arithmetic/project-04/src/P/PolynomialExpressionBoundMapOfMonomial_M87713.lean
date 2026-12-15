import P.ExistsResidueSpecialization_M28273
set_option autoImplicit false

namespace AlgebraicCoordinates_1.C
open E291425 Polynomial
noncomputable section
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [IsCurveFunctionField k Φ]
  [Field E] [Algebra k E] [IsCurveFunctionField k E] [Field L] [Algebra k L] [IsCurveFunctionField k L]

def EquivariantDomainMap (O : Place_1 k Φ) (a : Φ) : Prop := ∀ v, v ≠ O → v.domain_vector_condition a 0
structure MinimalPole (O : Place_1 k Φ) (x : Φ) : Prop where
  reg : EquivariantDomainMap O x
  neg : O.valuation_pow_degree_le_of_total_degree_le x < 0
  min : ∀ a, EquivariantDomainMap O a → O.valuation_pow_degree_le_of_total_degree_le a < 0 → O.valuation_pow_degree_le_of_total_degree_le a ≤ O.valuation_pow_degree_le_of_total_degree_le x
variable {O : Place_1 k Φ} {a x : Φ}

omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem domain_iff_le_exponent (v : Place_1 k Φ) {n : ℤ} (hn : n ≤ 0) : v.domain_vector_condition a n ↔ n ≤ v.valuation_pow_degree_le_of_total_degree_le a :=
  v.order_condition_iff_div_uniformizer.trans ⟨fun h => h.elim (fun e => by simpa [e] using hn) id, .inr⟩
theorem EquivariantDomainMap.map_ne_zero_and_degree_eq (h : EquivariantDomainMap O a) : (finrank_adjoin_le_card_of_galois_labels k a : ℤ) = max (-O.valuation_pow_degree_le_of_total_degree_le a) 0 := by
  rw [← pole_degree_formula, finsum_eq_single _ O fun v wed_100 => max_eq_right (neg_nonpos.2 ((domain_iff_le_exponent v le_rfl).1 (h v wed_100)))]
theorem EquivariantDomainMap.const (h : EquivariantDomainMap O a) (h0 : 0 ≤ O.valuation_pow_degree_le_of_total_degree_le a) : ∃ c : k, a = algebraMap k Φ c := by
  by_contra e
  have h1 := flag_rank_pos (transcendental_alg_equiv_iff.2 (not_exists.1 e))
  have h2 := h.map_ne_zero_and_degree_eq
  omega
omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem EquivariantDomainMap.vanishing_of_homogeneous_saturation (h : EquivariantDomainMap O x) (α β : k) : EquivariantDomainMap O (α • x + algebraMap k Φ β) :=
  fun v wed_100 => ((h v wed_100).smul α).add (v.constant_regular_at_place β)
theorem MinimalPole.polynomial_expression_bound_map_of_monomials (h : MinimalPole O x) (ha : EquivariantDomainMap O a) (h1 : O.valuation_pow_degree_le_of_total_degree_le x ≤ O.valuation_pow_degree_le_of_total_degree_le a) : ∃ α β : k, a = α • x + algebraMap k Φ β := by
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  obtain ⟨α, hα⟩ := O.valuation_specialization_of_injective (u := a * x⁻¹) (by
    simpa using ((O.valuation_exponent_spec_1 a).mono h1).mul (O.valuation_exponent_spec_1 x⁻¹))
  have h2 := hα.mul (O.valuation_exponent_spec_1 x)
  rw [sub_mul, inv_mul_cancel_right₀ x0, ← Algebra.smul_def, domain_iff_le_exponent _ (by have := h.neg; omega)] at h2
  have h3 : EquivariantDomainMap O (a - α • x) := fun v wed_100 => (ha v wed_100).fg_adjoin_and_is_transcendence_basis ((h.reg v wed_100).smul α)
  obtain ⟨β, e⟩ := h3.const (by_contra fun n => by have := h.min _ h3 (not_le.1 n); omega)
  exact ⟨α, β, by rw [← e, add_sub_cancel]⟩
omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem MinimalPole.vanishing_of_homogeneous_saturation (h : MinimalPole O x) {α : k} (hα : α ≠ 0) (β : k) :
    MinimalPole O (α • x + algebraMap k Φ β) ∧ O.valuation_pow_degree_le_of_total_degree_le (α • x + algebraMap k Φ β) = O.valuation_pow_degree_le_of_total_degree_le x := by
  have h1 := (domain_iff_le_exponent O h.neg.le).1 (((O.valuation_exponent_spec_1 x).smul α).add ((O.constant_regular_at_place β).mono h.neg.le))
  have h2 : O.valuation_pow_degree_le_of_total_degree_le (α • x + algebraMap k Φ β) < 0 := by_contra fun n => by
    have h3 := (((domain_iff_le_exponent O le_rfl).2 (not_lt.1 n)).fg_adjoin_and_is_transcendence_basis (O.constant_regular_at_place β)).smul α⁻¹
    rw [add_sub_cancel_right, inv_smul_smul₀ hα, domain_iff_le_exponent O le_rfl] at h3
    exact h3.not_gt h.neg
  exact ⟨⟨h.reg.vanishing_of_homogeneous_saturation α β, h2, fun a b c => (h.min a b c).trans h1⟩, (h.min _ (h.reg.vanishing_of_homogeneous_saturation α β) h2).antisymm h1⟩
omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem exists_minimal_pole_above (h : EquivariantDomainMap O a) (h0 : O.valuation_pow_degree_le_of_total_degree_le a < 0) : ∃ x, MinimalPole O x ∧ O.valuation_pow_degree_le_of_total_degree_le a ≤ O.valuation_pow_degree_le_of_total_degree_le x := by
  obtain ⟨_, ⟨x, h1, h2, rfl⟩, h3⟩ := Int.exists_greatest_of_bdd (P := fun n => ∃ x, EquivariantDomainMap O x ∧ n < 0 ∧ O.valuation_pow_degree_le_of_total_degree_le x = n)
    ⟨0, fun _ ⟨_, _, e, _⟩ => e.le⟩ ⟨_, a, h, h0, rfl⟩
  exact ⟨x, ⟨h1, h2, fun b c d => h3 _ ⟨b, c, d, rfl⟩⟩, h3 _ ⟨a, h, h0, rfl⟩⟩

theorem MinimalPole.homogeneous_mem_span_of_degree_gt (h : MinimalPole O x) {m n : ℕ} (hm : -(m : ℤ) ≤ O.valuation_pow_degree_le_of_total_degree_le x) (S : Finset (Place_1 k Φ)) (hS : O ∉ S)
    (hn : m * n < S.card) : ∃ V : Finset k, n < V.card ∧ ∀ c ∈ V, ∃ v ∈ S, v.domain_vector_condition (x - algebraMap k Φ c) 1 := by
  classical
  choose! c hc using fun v (wed_100 : v ∈ S) => v.valuation_specialization_of_injective (h.reg v fun e => hS (e ▸ wed_100))
  refine ⟨S.image c, Nat.lt_of_mul_lt_mul_left (hn.trans_le (Finset.card_le_mul_card_image S m fun b _ => ?_)),
    fun b hb => (Finset.mem_image.1 hb).elim fun v e => ⟨v, e.1, by rw [← e.2]; exact hc v e.1⟩⟩
  obtain ⟨h1, h2⟩ := h.vanishing_of_homogeneous_saturation one_ne_zero (-b)
  rw [one_smul, map_neg, ← sub_eq_add_neg] at h1 h2
  have h0 : x - algebraMap k Φ b ≠ 0 := fun e => by simpa [e] using h1.neg
  obtain ⟨T, t1, t2⟩ := exists_finset_covering_complex_roots (k := k) (x - algebraMap k Φ b)
  have h3 := Finset.card_le_card (show S.filter (c · = b) ⊆ T from fun v wed_100 => by
    obtain ⟨e1, rfl⟩ := Finset.mem_filter.1 wed_100
    exact (t1 v).2 ((v.domain_condition_iff_valuation_le h0).1 (hc v e1)))
  have h4 := Finset.card_nsmul_le_sum T _ (1 : ℤ) fun v wed_100 => (t1 v).1 wed_100
  rw [t2, h1.reg.map_ne_zero_and_degree_eq, h2, nsmul_one] at h4
  omega

omit [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ] in
theorem coeff_prod_linear_valuation_bound (W : Place_1 k Φ) {ι : Type} (s : Finset ι) (ρ : ι → Φ) (n : ι → ℤ) (h : ∀ i, n i ≤ 0 ∧ W.domain_vector_condition (ρ i) (n i)) :
    ∀ j, W.domain_vector_condition ((∏ i ∈ s, (X - C (ρ i))).coeff j) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j; rw [Finset.prod_empty, coeff_one]; split_ifs; exacts [W.order_one_iff_nonunit, W.local_rank_bound_of_over _]
  | insert i s hi ih =>
    intro j
    rw [Finset.prod_insert hi, Finset.sum_insert hi, sub_mul, coeff_sub, coeff_C_mul]
    refine Place_1.domain_vector_condition.fg_adjoin_and_is_transcendence_basis ?_ ((h i).2.mul (ih j))
    rcases j with _ | j
    · rw [coeff_X_mul_zero]; exact W.local_rank_bound_of_over _
    · rw [coeff_X_mul]; exact (ih j).mono (by have := (h i).1; omega)

theorem embedding_invariant_comp {M : Type} [Field M] [Algebra k M] [IsCurveFunctionField k M] (φ : E →ₐ[k] L) (ψ : L →ₐ[k] M) :
    exi_111 (ψ.comp φ) = exi_111 ψ * exi_111 φ := by
  obtain ⟨t, h1, -⟩ := IsCurveFunctionField.out (k := k) (Φ := E)
  have h2 := coordinate_ratio_le_height (k := k) ![t, 1] 0 1
  have h3 := flag_rank_pos h1
  have h4 := (height_map_2 (ψ.comp φ) ![t, 1]).symm.trans (height_map_2 ψ fun i => φ (![t, 1] i))
  rw [height_map_2 φ, ← mul_assoc] at h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one] at h2
  exact_mod_cast mul_right_cancel₀ (by omega) h4

theorem exists_minimal_vanishing_polynomial (φ : E →ₐ[k] L) {O : Place_1 k L} {x : L} (h : EquivariantDomainMap O x) (h0 : O.valuation_pow_degree_le_of_total_degree_le x ≤ 0) :
    ∃ p : E[X], p.Monic ∧ Irreducible p ∧ p.natDegree ≤ exi_111 φ ∧ p.eval₂ (φ : E →+* L) x = 0 ∧
      (∀ q : E[X], q.degree < p.degree → q.eval₂ (φ : E →+* L) x = 0 → q = 0) ∧
      ∀ j, EquivariantDomainMap (exists_residue_specialization φ O) (p.coeff j) ∧ O.valuation_pow_degree_le_of_total_degree_le x ≤ (exists_residue_specialization φ O).valuation_pow_degree_le_of_total_degree_le (p.coeff j) := by
  classical
  letI : Algebra E L := (φ : E →+* L).toAlgebra
  haveI : IsScalarTower k E L := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have e0 : Module.finrank E L = exi_111 φ :=
    Algebra.finrank_eq_of_equiv_equiv φ.equivFieldRange.toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  haveI : FiniteDimensional E L := Module.finite_of_finrank_pos (e0 ▸ embedding_rank_pos φ)
  have hx : IsIntegral E x := .of_finite E x
  let M := IntermediateField.normalClosure E L (AlgebraicClosure L)
  let j : E →ₐ[k] M := IsScalarTower.toAlgHom k E M
  haveI : IsCurveFunctionField k M := by
    obtain ⟨t, h1, -⟩ := IsCurveFunctionField.out (k := k) (Φ := E)
    have := (ess_finite_type_and_trdeg_le_one (k := k) (Φ := E)).1
    have : Algebra.EssFiniteType k M := .comp k E M
    have h2 : Transcendental k (algebraMap E M t) := (transcendental_algebraMap_iff (algebraMap E M).injective).2 h1
    refine ⟨_, h2, finite_dimensional_of_trdeg_le_one ?_ h2⟩
    rw [← trdeg_add_eq k E, trdeg_eq_zero (R := E) (A := M), add_zero]
    exact ess_finite_type_and_trdeg_le_one.2
  have sp : ((minpoly E x).map (algebraMap E M)).Splits := by
    rw [← minpoly.algebraMap_eq (algebraMap L M).injective]
    exact Normal.splits inferInstance _
  have e1 := sp.eq_prod_roots_of_monic ((minpoly.monic hx).map _)
  have e2 := (card_roots' ((minpoly E x).map (algebraMap E M))).trans (natDegree_map_le.trans (minpoly.natDegree_le x))
  have spe_100 : ∀ ρ ∈ ((minpoly E x).map (algebraMap E M)).roots, ∃ ψ : L →ₐ[k] M, ψ x = ρ ∧ ψ.comp φ = j := fun ρ hρ => by
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := E) (x := ρ) (y := algebraMap L M x) (.of_finite E _) (by
      rw [minpoly.algebraMap_eq (algebraMap L M).injective, aeval_def, ← eval_map]
      exact isRoot_of_mem_roots hρ)
    exact ⟨((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).restrictScalars k, hσ,
      AlgHom.ext ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).commutes⟩
  obtain ⟨n, ρ, finite_prime_condition_of_max_valuation_diff⟩ : ∃ (n : ℕ) (ρ : Fin n → M), ((minpoly E x).map (algebraMap E M)).roots = Finset.univ.val.map ρ := by
    induction ((minpoly E x).map (algebraMap E M)).roots using Quotient.inductionOn with
    | h l => exact ⟨_, l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  rw [finite_prime_condition_of_max_valuation_diff] at e1 e2 spe_100
  rw [Multiset.card_map, Finset.card_val, Finset.card_fin, e0] at e2
  choose ψ p1 p2 using fun i => spe_100 _ (Multiset.mem_map_of_mem ρ (Finset.mem_univ_val i))
  have key : ∀ (W : Place_1 k M) i, W.domain_vector_condition (j ((minpoly E x).coeff i))
      (∑ l, if exists_residue_specialization (ψ l) W = O then exists_common_coordinate_indexing (ψ l) W * O.valuation_pow_degree_le_of_total_degree_le x else 0) := fun W i => by
    have h1 := coeff_prod_linear_valuation_bound W Finset.univ ρ (fun l => if exists_residue_specialization (ψ l) W = O then exists_common_coordinate_indexing (ψ l) W * O.valuation_pow_degree_le_of_total_degree_le x else 0) (fun l => by
      rw [← p1]
      split_ifs with e
      · exact ⟨mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0, (residue_specialization_condition_iff _ _ _ _).2 (e ▸ O.valuation_exponent_spec_1 x)⟩
      · exact ⟨le_rfl, (domain_condition_specialization_iff _ _ _).2 (h _ e)⟩) i
    rw [Multiset.map_map] at e1
    rwa [show ∏ l, (X - C (ρ l)) = _ from e1.symm, coeff_map] at h1
  have derivation_residue_set : ∀ l W, exists_residue_specialization (ψ l) W = O → exists_residue_specialization j W = exists_residue_specialization φ O := fun l W e => by rw [← p2 l, ramification_index_comp, e]
  refine ⟨_, minpoly.monic hx, minpoly.irreducible hx, e0 ▸ minpoly.natDegree_le x, minpoly.aeval E x,
    fun q a b => by_contra fun c => (minpoly.degree_le_of_ne_zero E x c b).not_gt a, fun i => ⟨fun v wed_100 => ?_, ?_⟩⟩
  · obtain ⟨W, rfl⟩ := residue_specialization_surjective_1 j v
    have h1 := key W i
    rwa [Finset.sum_eq_zero fun l _ => if_neg fun e => wed_100 (derivation_residue_set l W e), domain_condition_specialization_iff] at h1
  have h1 : ∑ W ∈ exists_nearby_value_with_bounded_finset j (exists_residue_specialization φ O), ∑ l, (if exists_residue_specialization (ψ l) W = O then exists_common_coordinate_indexing (ψ l) W * O.valuation_pow_degree_le_of_total_degree_le x else 0) ≤
      ∑ W ∈ exists_nearby_value_with_bounded_finset j (exists_residue_specialization φ O), exists_common_coordinate_indexing j W * (exists_residue_specialization φ O).valuation_pow_degree_le_of_total_degree_le ((minpoly E x).coeff i) :=
    Finset.sum_le_sum fun W hW => by
      rw [← mem_glued_image_iff.1 hW, ← subgroup_invariant_map_injective]
      refine (domain_iff_le_exponent W (Finset.sum_nonpos fun l _ => ?_)).1 (key W i)
      split_ifs
      exacts [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0, le_rfl]
  have h2 : ∀ l, ∑ W ∈ exists_nearby_value_with_bounded_finset j (exists_residue_specialization φ O), (if exists_residue_specialization (ψ l) W = O then exists_common_coordinate_indexing (ψ l) W * O.valuation_pow_degree_le_of_total_degree_le x else 0) =
      exi_111 (ψ l) * O.valuation_pow_degree_le_of_total_degree_le x := fun l => by
    rw [← Finset.sum_filter, ← Finset.sum_mul, ← Nat.cast_sum, ← sum_reindex_successor (ψ l) O]
    congr 3
    ext W
    simp only [Finset.mem_filter, mem_glued_image_iff]
    exact ⟨fun e => e.2, fun e => ⟨derivation_residue_set l W e, e⟩⟩
  have h3 : ∑ l, exi_111 (ψ l) ≤ exi_111 j := Nat.le_of_mul_le_mul_right (by
    rw [Finset.sum_mul]
    simp only [← embedding_invariant_comp, p2, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ e2) (embedding_rank_pos φ)
  rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => h2 l, ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum,
    ← Nat.cast_sum, sum_reindex_successor] at h1
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonpos_right (Nat.cast_le.2 h3) h0).trans h1) (Nat.cast_pos.2 (embedding_rank_pos j))

theorem con_101 (φ : E →ₐ[k] L) {O : Place_1 k L} {x : L} {z : E} (h : MinimalPole O x) (h' : MinimalPole (exists_residue_specialization φ O) z) :
    O.valuation_pow_degree_le_of_total_degree_le x ≤ (exists_residue_specialization φ O).valuation_pow_degree_le_of_total_degree_le z ∧ ((exists_residue_specialization φ O).valuation_pow_degree_le_of_total_degree_le z ≤ O.valuation_pow_degree_le_of_total_degree_le x → ∃ (m : ℕ) (α β : ℕ → k), 0 < m ∧ m ≤ exi_111 φ ∧
      (m = 1 → exi_111 φ = 1) ∧ x ^ m + ∑ i ∈ Finset.range m, (α i • φ z + algebraMap k L (β i)) * x ^ i = 0 ∧
      (∀ α' β' : ℕ → k, ∑ i ∈ Finset.range m, (α' i • φ z + algebraMap k L (β' i)) * x ^ i = 0 →
        ∀ i < m, α' i = 0 ∧ β' i = 0) ∧
      ∀ c : k, c ^ m + ∑ i ∈ Finset.range m, β i * c ^ i = 0 → ∑ i ∈ Finset.range m, α i * c ^ i ≠ 0) := by
  obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, mul_vec_mem⟩ := exists_minimal_vanishing_polynomial φ h.reg h.neg.le
  have exists_nonarchimedean_product_approximation := O.transcendental_of_valuation_ne_zero h.neg.ne
  have m0 := p2.natDegree_pos
  have le : O.valuation_pow_degree_le_of_total_degree_le x ≤ (exists_residue_specialization φ O).valuation_pow_degree_le_of_total_degree_le z := by_contra fun n => by
    obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap k E) p).1 ((lifts_iff_coeff_lifts p).2 fun i =>
      ((mul_vec_mem i).1.const (by_contra fun e => n ((mul_vec_mem i).2.trans (h'.min _ (mul_vec_mem i).1 (not_le.1 e))))).imp fun _ => Eq.symm)
    refine exists_nonarchimedean_product_approximation ⟨q, fun e => p1.ne_zero (by rw [e, Polynomial.map_zero]), ?_⟩
    rwa [eval₂_map, φ.comp_algebraMap] at transpose_mul_form_eq_form_mul
  refine ⟨le, fun ge => ?_⟩
  choose α β e using fun i => h'.polynomial_expression_bound_map_of_monomials (mul_vec_mem i).1 (ge.trans (mul_vec_mem i).2)
  have exi_136 : ∀ α' β' : ℕ → k, ∑ i ∈ Finset.range p.natDegree, (α' i • φ z + algebraMap k L (β' i)) * x ^ i = 0 →
      ∀ i < p.natDegree, α' i = 0 ∧ β' i = 0 := fun α' β' r i hi => by
    have h1 := congrArg (coeff · i) (closed_pair_orbit_bound (∑ i ∈ Finset.range p.natDegree, C (α' i • z + algebraMap k E (β' i)) * X ^ i)
      (by rw [Finset.sum_range, degree_eq_natDegree p1.ne_zero]; exact degree_sum_fin_lt _)
      (by simpa [eval₂_finset_sum] using r))
    simp only [finset_sum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, hi, if_true, coeff_zero] at h1
    have h2 : α' i = 0 := by_contra fun n => by simpa [h1] using (h'.vanishing_of_homogeneous_saturation n (β' i)).1.neg
    exact ⟨h2, by simpa [h2] using h1⟩
  have rel : x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, (α i • φ z + algebraMap k L (β i)) * x ^ i = 0 := by
    rw [p1.as_sum] at transpose_mul_form_eq_form_mul
    simpa [eval₂_finset_sum, e] using transpose_mul_form_eq_form_mul
  refine ⟨_, α, β, m0, projection_eq_of_bracket_eq_zero, fun e1 => ?_, rel, exi_136, fun c r r' => ?_⟩
  · rw [e1, Finset.sum_range_one, pow_one, pow_zero, mul_one, add_eq_zero_iff_neg_eq] at rel
    have a0 : α 0 ≠ 0 := fun n => by simpa [n, h.neg.ne] using congrArg O.valuation_pow_degree_le_of_total_degree_le rel
    obtain ⟨-, a2⟩ := h'.vanishing_of_homogeneous_saturation a0 (β 0)
    have a3 : ∀ w, w.valuation_pow_degree_le_of_total_degree_le x = exists_common_coordinate_indexing φ w * (exists_residue_specialization φ w).valuation_pow_degree_le_of_total_degree_le (α 0 • z + algebraMap k E (β 0)) := fun w => by
      rw [← subgroup_invariant_map_injective, map_add, map_smul, φ.commutes, ← rel, Place_1.valuation_neg]
    have le_one_sub_inv_mul := a3 O
    rw [a2, ← le.antisymm ge, eq_comm, mul_eq_right₀ h.neg.ne] at le_one_sub_inv_mul
    rw [← sum_reindex_successor φ (exists_residue_specialization φ O), Finset.sum_eq_single_of_mem O (mem_glued_image_iff.2 rfl) fun w hw n => ?_]
    · exact_mod_cast le_one_sub_inv_mul
    have iterate_two_pow_le_ack := (domain_iff_le_exponent w le_rfl).1 (h.reg w n)
    rw [a3, mem_glued_image_iff.1 hw, a2] at iterate_two_pow_le_ack
    exact absurd (mul_neg_of_pos_of_neg (Nat.cast_pos.2 (place_index_pos φ w)) h'.neg) iterate_two_pow_le_ack.not_gt
  · have h1 : p.IsRoot (algebraMap k E c) := by
      have h2 := congrArg (algebraMap k E) r
      have h3 := congrArg (fun t => z * algebraMap k E t) r'
      rw [IsRoot, p1.as_sum]
      simp only [map_add, map_sum, map_mul, map_pow, map_zero, Finset.mul_sum, mul_zero] at h2 h3
      simp only [eval_add, eval_pow, eval_X, eval_finset_sum, eval_mul, eval_C, e, add_mul, Finset.sum_add_distrib,
        Algebra.smul_def, mul_comm _ z, mul_assoc, h3, zero_add, h2]
    rw [← eq_of_monic_of_associated (monic_X_sub_C _) p1
      ((irreducible_X_sub_C _).associated_of_dvd p2 (dvd_iff_isRoot.2 h1))] at transpose_mul_form_eq_form_mul
    exact transcendental_alg_equiv_iff.1 exists_nonarchimedean_product_approximation c (by simpa [sub_eq_zero] using transpose_mul_form_eq_form_mul)

end
end AlgebraicCoordinates_1.C
