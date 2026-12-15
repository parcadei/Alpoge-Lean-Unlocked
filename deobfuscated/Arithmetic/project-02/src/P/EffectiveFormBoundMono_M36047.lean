import P.ModelLiftingPrinciples_M15797
import P.TorusApproximationOfLinearMaps_M81413

noncomputable section

open MvPolynomial w_arith.V.EffectiveForm_1
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition
open OppositeUnipotentFactorization Cone

private theorem lt_ex_1 (n : ℕ) : n < ex n := by
  have : n + 2 ≤ (n + 2) ^ (n + 2) := Nat.le_self_pow (by omega) _
  unfold ex; omega

private theorem exceptional_mono_2 : Monotone ex := fun a b h => by
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem succ_succ_sq_le_ex (n : ℕ) : (n + 2) ^ 2 ≤ ex n := Nat.pow_le_pow_right (by omega) (by omega)

private theorem quartic_le_ex {n : ℕ} (hn : 2 ≤ n) : (n + 2) ^ 4 ≤ ex n :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem monotone_iterate_ex_1 (g : ℕ) : Monotone fun k => ex^[k] g :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (lt_ex_1 _).le

private theorem iterate_dominates_quadratic (g k : ℕ) : k ≤ ex^[k] g := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [Function.iterate_succ_apply']; exact Nat.succ_le_of_lt (ih.trans_lt (lt_ex_1 _))

private theorem genus_growth_iterate_monotone {G : ℕ → ℕ} (hG : Num_100 G) (k b : ℕ) : ex^[k] b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (exceptional_mono_2 ih).trans (hG.2 _)

private theorem monotone_iterate_window_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (lt_ex_1 _).le.trans (hG.2 _)

private theorem ex_geometric_bound_le {G G' : ℕ → ℕ} (h : theta_locus_at 1 G G') (g : ℕ) : ex (geometric_bound_le_ack g) ≤ G' g := by
  have hlo_156 : ex^[9] g + 1 ≤ ex^[10] g := by
    rw [Function.iterate_succ_apply']; exact lt_ex_1 _
  have hT : ex^[9] g + 1 ≤ G^[99] g :=
    hlo_156.trans ((monotone_iterate_ex_1 g (by norm_num : 10 ≤ 99)).trans (genus_growth_iterate_monotone h.1 99 g))
  calc ex (geometric_bound_le_ack g) = ex^[ex^[9] g + 1] g := (Function.iterate_succ_apply' ex _ g).symm
    _ ≤ G^[ex^[9] g + 1] g := genus_growth_iterate_monotone h.1 _ _
    _ ≤ G^[G^[99] g] g := monotone_iterate_window_1 h.1 g hT
    _ ≤ G' g := h.2 g

private theorem parameter_power_bounds (g r : ℕ) (S₀ : Finset ℕ) (h_loc_5334 : bounded_triple g S₀) (hr : r ≤ 2 ^ (2 * g)) :
    2 * (bounded_standard_monomials g).card + (2 * g + 3) + r + geometric_bound_le_ack g + small g + small g * (1 + ∑ i ∈ S₀, i) ≤ ex (geometric_bound_le_ack g) := by
  have ten_101 : ∀ n, n ^ n ≤ ex n := fun n =>
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have ha : 4 * g + 4 ≤ ex g := by have := succ_succ_sq_le_ex g; nlinarith
  have h12 : ex g ≤ ex (ex g) := (lt_ex_1 _).le
  have h23 : ex (ex g) ≤ ex (ex (ex g)) := (lt_ex_1 _).le
  have neg_three_quarters_lt_im : ex (ex (ex g)) ≤ ex (ex (ex (ex g))) := (lt_ex_1 _).le
  have h4 : ex (ex (ex (ex g))) ≤ geometric_bound_le_ack g :=
    monotone_iterate_ex_1 g ((by norm_num : 4 ≤ 9).trans (iterate_dominates_quadratic g 9))
  have hcard : (bounded_standard_monomials g).card = (4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1) := by
    have h1 : ((4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ))).toNat = (4 * g + 2) ^ 2 + 2 * g + 1 := by
      have : (4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ)) = (((4 * g + 2) ^ 2 + 2 * g + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [bounded_standard_monomials, Finset.card_product, Finset.card_range, Int.card_Icc, h1]
  have hN : 2 * (bounded_standard_monomials g).card ≤ ex (ex g) := by
    rw [hcard]
    have h5 := quartic_le_ex (n := ex g) (by omega)
    have hb : 4 * g + 2 ≤ ex g := by omega
    have hc : 2 * g + 1 ≤ ex g := by omega
    have hb2 : (4 * g + 2) ^ 2 ≤ ex g ^ 2 := Nat.pow_le_pow_left hb 2
    calc 2 * ((4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1)) ≤ 2 * (ex g * (ex g ^ 2 + ex g)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul hb (by omega))
      _ ≤ (ex g + 2) ^ 4 := by nlinarith [Nat.zero_le (ex g ^ 4), Nat.zero_le (ex g ^ 3)]
      _ ≤ ex (ex g) := h5
  have hR : r ≤ ex (ex g) := by
    have e1 : 2 ^ (2 * g) ≤ (2 * g + 2) ^ (2 * g) := Nat.pow_le_pow_left (by omega) _
    have e2 : (2 * g + 2) ^ (2 * g) ≤ (2 * g + 2) ^ (2 * g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have spe_100 : ex (2 * g) ≤ ex (ex g) := exceptional_mono_2 (by omega)
    have finite_prime_condition_of_max_valuation_diff : ex (2 * g) = (2 * g + 2) ^ (2 * g + 2) := rfl
    omega
  have hW : small g ≤ ex (ex (ex g)) := by
    have h5 : (4 * g + 2) ^ 4 ≤ ex (ex g) :=
      (Nat.pow_le_pow_left (by omega) 4).trans (quartic_le_ex (n := ex g) (by omega))
    calc small g ≤ ((4 * g + 2) ^ 4) ^ ((4 * g + 2) ^ 4) := Nat.factorial_le_pow _
      _ ≤ ex ((4 * g + 2) ^ 4) := ten_101 _
      _ ≤ ex (ex (ex g)) := exceptional_mono_2 h5
  have hE : small g * (1 + ∑ i ∈ S₀, i) ≤ ex (ex (ex (ex g))) := by
    have hs : ∑ i ∈ S₀, i ≤ S₀.card * (2 * g) := by
      simpa using Finset.sum_le_card_nsmul S₀ id (2 * g) fun i hi => (h_loc_5334.2 i hi).2.le
    rw [h_loc_5334.1] at hs
    have h1 : 1 + ∑ i ∈ S₀, i ≤ ex (ex (ex g)) := by
      have := succ_succ_sq_le_ex (ex g)
      have : (4 * g + 4 + 2) ^ 2 ≤ (ex g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    calc small g * (1 + ∑ i ∈ S₀, i) ≤ ex (ex (ex g)) * ex (ex (ex g)) := Nat.mul_le_mul hW h1
      _ ≤ (ex (ex (ex g)) + 2) ^ 2 := by nlinarith
      _ ≤ ex (ex (ex (ex g))) := succ_succ_sq_le_ex _
  have abv_100 : 6 * geometric_bound_le_ack g ≤ ex (geometric_bound_le_ack g) := by have := succ_succ_sq_le_ex (geometric_bound_le_ack g); nlinarith
  omega

private theorem effective_form_bound_mono {σ : Type} {s t : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded_1 s p) (hst : s ≤ t) :
    Bounded_1 t p :=
  ⟨h.1.trans hst, h.2.trans (Nat.pow_le_pow_right (by norm_num) hst)⟩

private theorem map_id_1 {R : Type} [CommRing R] {g : ℕ} (C : FixedPairDecomposition R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk card_mul_error_le f =>
    simp only [FixedPairDecomposition.map, FixedPairDecomposition.mk.injEq, true_and]
    funext j
    ext n
    simp

private theorem aeval_dual_number {L σ : Type} [Field L] [Fintype σ] (x y : σ → L) (p : MvPolynomial σ ℤ) :
    aeval (fun k => algebraMap L (DualNumber L) (x k) + DualNumber.eps * algebraMap L (DualNumber L) (y k)) p =
      algebraMap L (DualNumber L) (aeval x p) +
        DualNumber.eps * algebraMap L (DualNumber L) (∑ k, y k * aeval x (pderiv k p)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    have hX : ∑ k, y k * aeval x (pderiv k (X i : MvPolynomial σ ℤ)) = y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [pderiv_X_of_ne (Ne.symm hk)]
      · simp
    have hs : ∑ k, y k * aeval x (pderiv k (p * X i)) =
        aeval x p * y i + x i * ∑ k, y k * aeval x (pderiv k p) := by
      rw [← hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [map_mul, map_mul, aeval_X, aeval_X, hp, hs]
    simp only [map_add, map_mul]
    linear_combination (algebraMap L (DualNumber L) (∑ k, y k * aeval x (pderiv k p)) *
      algebraMap L (DualNumber L) (y i)) * DualNumber.eps_mul_eps (R := L)

private theorem dual_number_eps_coeff_unique {L : Type} [Field L] {a a' c c' : L}
    (h : algebraMap L (DualNumber L) a + DualNumber.eps * algebraMap L (DualNumber L) c =
      algebraMap L (DualNumber L) a' + DualNumber.eps * algebraMap L (DualNumber L) c') : c = c' := by
  have := congrArg TrivSqZeroExt.snd h
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using this

variable {g N q : ℕ} {S₀ S : Finset ℕ} {co : Fin N → ℕ × ℤ}
  {P : Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ}

private def standard_monomial_relations (g : ℕ) (S₀ S : Finset ℕ) (co : Fin N → ℕ × ℤ)
    (P : Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ) : Prop :=
  ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (C : FixedPairDecomposition L g), C.IsForm_1 S₀ →
    ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
      ((∃ D, (C.map ρ).pair_decomposition_compatible_1 S b D ∧ D.exists_embedding_tensor_retraction co = z) ↔
        ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
      {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

private theorem exists_solution_iff_decomposition (hP : standard_monomial_relations g S₀ S co P) {L : Type} [Field L] [CharZero L] (C : FixedPairDecomposition L g)
    (hC : C.IsForm_1 S₀) (z : Fin N → L) :
    (∃ w : Fin (2 * g + 3) → L, ∀ i, aeval (Sum.elim (C.exists_embedding_tensor_retraction co) (Sum.elim z w)) (P i) = 0) ↔
      ∃ b D, C.pair_decomposition_compatible_1 S b D ∧ D.exists_embedding_tensor_retraction co = z := by
  have local_valuation_transfer_of_variable_family : ∀ b : Fin (2 * g) → L, (∃ D, C.pair_decomposition_compatible_1 S b D ∧ D.exists_embedding_tensor_retraction co = z) ↔
      ∃ u : Fin 3 → L, ∀ i, aeval (Sum.elim (C.exists_embedding_tensor_retraction co) (Sum.elim z (Fin.append b u))) (P i) = 0 := fun b => by
    simpa only [map_id_1, RingHom.coe_id, Function.id_comp] using (hP L L (RingHom.id L) C hC z b).1
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun h => w (Fin.castAdd 3 h), (local_valuation_transfer_of_variable_family _).2 ⟨fun j => w (Fin.natAdd (2 * g) j), ?_⟩⟩
    rwa [Fin.append_castAdd_natAdd]
  · rintro ⟨b, hb⟩
    obtain ⟨u, hu⟩ := (local_valuation_transfer_of_variable_family b).1 hb
    exact ⟨Fin.append b u, hu⟩

private theorem solution_of_fixed_pair (hg : 0 < g) (special_linear : number_field_size_condition) (h_arg_13460 : rational_exponent_condition) (hP : standard_monomial_relations g S₀ S co P)
    {L : Type} [Field L] [CharZero L] (C : FixedPairDecomposition L g) (hC : C.IsForm_1 S₀) (w : Fin N ⊕ Fin (2 * g + 3) → L)
    (hw : ∀ i, aeval (Sum.elim (C.exists_embedding_tensor_retraction co) w) (P i) = 0) (v : Fin N ⊕ Fin (2 * g + 3) → L)
    (wed_100 : ∀ i, ∑ l, v l * aeval (Sum.elim (C.exists_embedding_tensor_retraction co) w) (pderiv (Sum.inr l) (P i)) = 0) : v = 0 := by
  classical
  set ρ : L →+* DualNumber L := algebraMap L (DualNumber L) with hρ
  let z : (Fin N ⊕ Fin (2 * g + 3) → L) → Fin N → DualNumber L :=
    fun t p => ρ (w (Sum.inl p)) + DualNumber.eps * ρ (t (Sum.inl p))
  let u : (Fin N ⊕ Fin (2 * g + 3) → L) → Fin (2 * g + 3) → DualNumber L :=
    fun t j => ρ (w (Sum.inr j)) + DualNumber.eps * ρ (t (Sum.inr j))
  have heq : ∀ t : Fin N ⊕ Fin (2 * g + 3) → L,
      (∀ i, ∑ l, t l * aeval (Sum.elim (C.exists_embedding_tensor_retraction co) w) (pderiv (Sum.inr l) (P i)) = 0) →
      ∀ i, aeval (Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim (z t) (u t))) (P i) = 0 := by
    intro t ht i
    have h := aeval_dual_number (Sum.elim (C.exists_embedding_tensor_retraction co) w) (Sum.elim 0 t) (P i)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ht i, hw i,
      map_zero, mul_zero, add_zero] at h
    have exists_ad_nilpotent_eigenvector_of_row_pairings : Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim (z t) (u t)) = fun k =>
        algebraMap L (DualNumber L) (Sum.elim (C.exists_embedding_tensor_retraction co) w k) +
          DualNumber.eps * algebraMap L (DualNumber L) (Sum.elim 0 t k) := by
      funext k
      rcases k with p | p | j <;> simp [z, u, ρ]
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
    exact h
  have h₀ := heq 0 fun i => by simp
  have h₁ := heq v wed_100
  have h_loc_18716 : IsUnit (small g : DualNumber L) := by
    have : (small g : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    simpa using this.isUnit.map ρ
  have com_102 : (C.map ρ).theta_value_entry_nonvanishing := BaseChange.normalized_gap_basis_map ρ hC.1
  have hme_100 : ∀ t, (∀ i, aeval (Sum.elim (ρ ∘ C.exists_embedding_tensor_retraction co) (Sum.elim (z t) (u t))) (P i) = 0) →
      ∃ D, (C.map ρ).pair_decomposition_compatible_1 S (fun h => u t (Fin.castAdd 3 h)) D ∧ D.exists_embedding_tensor_retraction co = z t := fun t ht =>
    (hP L _ ρ C hC (z t) _).1.2 ⟨fun j => u t (Fin.natAdd (2 * g) j), by rwa [Fin.append_castAdd_natAdd]⟩
  obtain ⟨D₀, h_loc_8654, hz₀⟩ := hme_100 0 h₀
  obtain ⟨D₁, h_le_6526, hz₁⟩ := hme_100 v h₁
  have hI : (Ideal.span {DualNumber.eps} : Ideal (DualNumber L)) ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
  have hb : (fun h => u v (Fin.castAdd 3 h)) = fun h => u 0 (Fin.castAdd 3 h) :=
    h_arg_13460 (DualNumber L) g (C.map ρ) D₁ D₀ S _ _ _ hg h_loc_18716 com_102 hI (fun h => Ideal.mem_span_singleton.2
      (Dvd.intro (ρ (v (Sum.inr (Fin.castAdd 3 h)))) (by simp only [u, Pi.zero_apply, map_zero, mul_zero, add_zero]; ring)))
      h_le_6526 h_loc_8654
  have hD : D₁ = D₀ := ((special_linear (DualNumber L) g (C.map ρ) hg h_loc_18716 com_102).1 S _ D₀ h_loc_8654.1).2.1 D₁ (hb ▸ h_le_6526.1)
  have hz : z v = z 0 := by rw [← hz₁, ← hz₀, hD]
  have hw' : Fin.append (fun h => u 0 (Fin.castAdd 3 h)) (fun j => u v (Fin.natAdd (2 * g) j)) = u v := by
    rw [← hb, Fin.append_castAdd_natAdd]
  have hu : (fun j => u v (Fin.natAdd (2 * g) j)) = fun j => u 0 (Fin.natAdd (2 * g) j) :=
    (hP L _ ρ C hC (z 0) (fun h => u 0 (Fin.castAdd 3 h))).2
      (show ∀ i, _ by rw [hw', ← hz]; exact h₁) (show ∀ i, _ by rw [Fin.append_castAdd_natAdd]; exact h₀)
  funext k
  rcases k with p | j
  · exact dual_number_eps_coeff_unique (congrFun hz p)
  · induction j using Fin.addCases with
    | left h => exact dual_number_eps_coeff_unique (congrFun hb h)
    | right j => exact dual_number_eps_coeff_unique (congrFun hu j)

attribute [local irreducible] geometric_bound_le_ack small

theorem polynomial_system_reduction : phase_action_mv_polynomial_hypothesis := by
  intro h_arg_11697 h_loc_11712 h_loc_20039 h_mem_1570 G G' blo_104 g S₀ hg h_loc_5334
  classical
  let co : Fin (bounded_standard_monomials g).card → ℕ × ℤ := fun p => ((bounded_standard_monomials g).equivFin.symm p).1
  have hinj : Function.Injective co := fun p p' h => (bounded_standard_monomials g).equivFin.symm.injective (Subtype.ext h)
  have hrange : Set.range co = bounded_standard_monomials g := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩; exact ((bounded_standard_monomials g).equivFin.symm p).2
    · intro hx; exact ⟨(bounded_standard_monomials g).equivFin ⟨x, hx⟩, by simp [co]⟩
  let cells : Finset (Finset ℕ) := (Finset.range (2 * g)).powerset.filter (bounded_triple g)
  have hmem : ∀ S, S ∈ cells ↔ bounded_triple g S := fun S => by
    simp only [cells, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    exact fun h i hi => Finset.mem_range.2 (h.2 i hi).2
  let cell : Fin cells.card → Finset ℕ := fun i => (cells.equivFin.symm i).1
  have hcell : ∀ i, bounded_triple g (cell i) := fun i => (hmem _).1 (cells.equivFin.symm i).2
  let base : Fin cells.card := cells.equivFin ⟨S₀, (hmem S₀).2 h_loc_5334⟩
  have hbase : cell base = S₀ := by simp [cell, base]
  have h_inj_70 : Function.Injective cell := fun i i' h => cells.equivFin.symm.injective (Subtype.ext h)
  have h_loc_11572 : Set.range cell = {S | bounded_triple g S} := by
    ext S
    constructor
    · rintro ⟨i, rfl⟩; exact hcell i
    · intro hS; exact ⟨cells.equivFin ⟨S, (hmem S).2 hS⟩, by simp [cell]⟩
  have hr : cells.card ≤ 2 ^ (2 * g) := by
    simpa using Finset.card_filter_le (Finset.range (2 * g)).powerset (bounded_triple g)
  obtain ⟨E, h_loc_3752, hE⟩ := h_loc_11712 g _ S₀ co hg h_loc_5334 hinj hrange
  choose δ h_le_140 hδ using fun i => h_loc_20039 g _ (cell i) co hg (hcell i) hinj hrange
  choose P hPb hP using fun i => h_mem_1570 g _ S₀ co hg h_loc_5334 hinj hrange (cell i) (hcell i)
  let Q : System := ⟨(bounded_standard_monomials g).card, 2 * g + 3, cells.card, geometric_bound_le_ack g, fun p => (co p).2, small g,
    small g * (1 + ∑ i ∈ S₀, i), Finset.univ.filter fun p => co p ∈ standard_monomials g, base, E, P, δ⟩
  have hsize : geometric_bound_le_ack g ≤ G' g := (lt_ex_1 _).le.trans (ex_geometric_bound_le blo_104 g)
  refine ⟨Q, co, cell, ⟨⟨hrange, fun p => rfl, fun p => by simp [Q]⟩, ⟨rfl, rfl⟩, ⟨hbase, h_inj_70, h_loc_11572⟩,
    hE, fun L _ _ C hC z => exists_solution_iff_decomposition (hP z.1) C hC z.2,
    fun L _ _ C S b hC hb v wed_100 => solution_of_fixed_pair hg h_arg_11697.finite_set_bound_12 h_arg_11697.eq_of_coefficient_map_eq (hP S) C hC b hb v wed_100,
    fun R _ D S => hδ S R D⟩, ?_, fun i => ⟨effective_form_bound_mono (h_loc_3752 i) hsize, fun S =>
      ⟨effective_form_bound_mono (hPb S i) hsize, effective_form_bound_mono (h_le_140 S i) hsize⟩⟩⟩
  have h₁ := parameter_power_bounds g cells.card S₀ h_loc_5334 hr
  have h₂ := ex_geometric_bound_le blo_104 g
  show 2 * (bounded_standard_monomials g).card + (2 * g + 3) + cells.card + geometric_bound_le_ack g + small g + small g * (1 + ∑ i ∈ S₀, i) ≤ G' g
  omega

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition
