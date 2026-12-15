module
public import P.SubextensionBoundLift_M32514
public import P.Jump_M35996
public import P.LeThreePowOfPosLogLe_M62317
public import P.BoundedRenameOfLe_M96679

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

namespace intermediate_field_bound_of_growth_duality

section PolynomialHomogenization
variable {σ : Type}

private def iterated_polynomial_size (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem polynomial_size_eq_sum_of_support_subset {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    iterated_polynomial_size P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.1 ha, Int.natAbs_zero]

private theorem nested_polynomial_size_add_le (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset (support_add (p := P) (q := Q)),
    polynomial_size_eq_sum_of_support_subset (Finset.subset_union_left (s₂ := Q.support)),
    polynomial_size_eq_sum_of_support_subset (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem polynomial_size_monomial_le (m : σ →₀ ℕ) (c : ℤ) : iterated_polynomial_size (monomial m c) = c.natAbs := by
  classical
  unfold iterated_polynomial_size
  rw [support_monomial]
  split_ifs with h <;> simp [h, coeff_monomial]

private theorem polynomial_size_sum_le_1 {β : Type} (s : Finset β) (f : β → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∑ j ∈ s, f j) ≤ ∑ j ∈ s, iterated_polynomial_size (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterated_polynomial_size]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nested_polynomial_size_add_le _ _).trans (Nat.add_le_add_left ih _)

end PolynomialHomogenization

variable {k : Type} [Field k] [NumberField k]

abbrev indexed_field_of_char_zero (k : Type) [Field k] [CharZero k] : FinitelyIndexedField where
  K := k
  τ := Empty
  y := Empty.elim
  indep := algebraicIndependent_empty_type

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : Alg_102 g y x) : Alg_102 g' y x :=
  let ⟨H, hH, hb, h0⟩ := hx
  ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, h0⟩

theorem algebraic_size_under_embedding {g : ℕ} {x : k} (hx : Exceptional_1 g fun _ : Unit => x) :
    Alg_102 g (indexed_field_of_char_zero k).y x :=
  exceptional_of_injective_extension (f := fun _ : Unit => (none : Option Empty)) (fun _ _ _ => rfl) hx

theorem finrank_span_le_of_generic_relations {g : ℕ} {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (hex : Exceptional_1 g fun _ : Unit => θ) : finrank ℚ k ≤ g := by
  obtain ⟨H, hH, hb, hz⟩ := hex
  set p : Polynomial ℤ := MvPolynomial.pUnitAlgEquiv ℤ H with hp
  have exi_115 : Polynomial.aeval θ p = 0 := by
    rw [Polynomial.aeval_def, hp, MvPolynomial.eval₂_const_pUnitAlgEquiv, ← MvPolynomial.aeval_def, hz]
  have hp0 : p ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.pUnitAlgEquiv ℤ).injective).2 hH
  have exists_weighted_homogeneous_monic_relation : p.natDegree ≤ g := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rw [hp, MvPolynomial.coeff_uniqueAlgEquiv]
    by_contra h
    have h1 := le_totalDegree (mem_support_iff.2 h)
    rw [Finsupp.sum_single_index rfl] at h1
    exact absurd (h1.trans hb.1) (by exact_mod_cast not_le.2 hN)
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  have tan_101 : p.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 hp0
  have hdvd : minpoly ℚ θ ∣ p.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ θ (by rw [Polynomial.aeval_map_algebraMap, exi_115])
  have h1 := IntermediateField.adjoin.finrank hint
  rw [hθ, IntermediateField.finrank_top'] at h1
  rw [h1]
  exact (Polynomial.natDegree_le_of_dvd hdvd tan_101).trans (Polynomial.natDegree_map_le.trans exists_weighted_homogeneous_monic_relation)

theorem algebraic_size_pow {G : ℕ → ℕ} (hG : Num_100 G) (hA : Pol_100.integral_subfield_condition_1 G) {g : ℕ} {θ : k}
    (hex : Exceptional_1 g fun _ : Unit => θ) : ∀ i, Alg_102 (G^[i + 1] g) (indexed_field_of_char_zero k).y (θ ^ i) := by
  have hθ : Alg_102 g (indexed_field_of_char_zero k).y θ := algebraic_size_under_embedding hex
  intro i
  induction i with
  | zero =>
    have h := (hA (indexed_field_of_char_zero k) g θ θ hθ hθ).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [Int.cast_one] at h
    rw [pow_zero, zero_add, Function.iterate_one]
    exact h
  | succ i ih =>
    have h := (hA (indexed_field_of_char_zero k) (G^[i + 1] g) (θ ^ i) θ ih (alg_111 (hG.le_iterate_of_growth _ _) hθ)).2.1
    rw [pow_succ, Function.iterate_succ_apply' G (i + 1) g]
    exact h

theorem exists_rational_imaginary_decomposition {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (x : k) :
    ∃ a : Fin (finrank ℚ k) → ℚ, x = ∑ j, (a j : k) * θ ^ (j : ℕ) := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  have hn : (minpoly ℚ θ).natDegree = finrank ℚ k := by
    have h1 := IntermediateField.adjoin.finrank hint
    rw [hθ, IntermediateField.finrank_top'] at h1
    exact h1.symm
  have hx : x ∈ Algebra.adjoin ℚ {θ} := by
    have h : x ∈ (IntermediateField.adjoin ℚ {θ}).toSubalgebra := hθ ▸ IntermediateField.mem_top
    rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic] at h
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨f, rfl⟩ := hx
  have hf : Polynomial.aeval θ (f %ₘ minpoly ℚ θ) = Polynomial.aeval θ f :=
    Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℚ θ)
  have exists_weighted_homogeneous_monic_relation : (f %ₘ minpoly ℚ θ).natDegree < finrank ℚ k :=
    hn ▸ Polynomial.natDegree_modByMonic_lt f (minpoly.monic hint) (minpoly.ne_one ℚ θ)
  refine ⟨fun j => (f %ₘ minpoly ℚ θ).coeff j, ?_⟩
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hf, Polynomial.aeval_eq_sum_range' exists_weighted_homogeneous_monic_relation, Finset.sum_range]
  simp [Rat.smul_def]

def genus_iterate_bound (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[g + 6] g

theorem exists_bounded_integral_coordinates {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) {g : ℕ} {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (hex : Exceptional_1 g fun _ : Unit => θ) {x : k}
    (hx : logHeight₁ x ≤ g) : ∃ m : Fin (finrank ℚ k) → ℤ,
      ((2 ^ genus_iterate_bound G g).factorial : k) * x = ∑ j, (m j : k) * θ ^ (j : ℕ) ∧
      ∀ j, (m j).natAbs ≤ (2 ^ genus_iterate_bound G g).factorial * 2 ^ (genus_iterate_bound G g + 1) := by
  classical
  set E := indexed_field_of_char_zero k
  set n := finrank ℚ k
  have hn : n ≤ g := finrank_span_le_of_generic_relations hθ hex
  set g₂ := G^[g + 5] g
  have hS : genus_iterate_bound G g = G g₂ := Function.iterate_succ_apply' G (g + 5) g
  rw [hS]
  have ten_101 : ∀ j : Fin n, Alg_102 g₂ E.y (θ ^ (j : ℕ)) := fun j =>
    alg_111 (hG.iterate_le_size_add_mul (by have := j.isLt; omega) le_rfl) (algebraic_size_pow hG hT.1.1 hex j)
  have h7 : 7 * (g + 1) * (n + 1) ≤ g₂ := by
    have h2 : g + 1 ≤ G^[2] g := by have := hG.add_le_iterate_succ_of_le_iterate_2 2 g; omega
    have h3 : 7 * (g + 1) ≤ G^[2 + 1] g := hG.mat_101 (by have := hG.thousand_le_majorant g; omega) h2
    have h4 : 7 * (g + 1) * (n + 1) ≤ G^[2 + 1 + 1] g := hG.mat_101 h3 (hG.up (i := 2) (by omega) (by omega))
    exact hG.up h4 (by omega)
  have hxs : Alg_102 g₂ E.y x :=
    alg_111 h7 (algebraic_size_under_embedding (exceptional_of_log_height hx))
  have h_loc_246 : E.Inv_100 g₂ (Empty.elim : Empty → k) :=
    ⟨by simp [E, indexed_field_of_char_zero], by simp, fun l => l.elim⟩
  have h_loc_15819 : E.Inv_100 g₂ (fun j : Fin n => θ ^ (j : ℕ)) :=
    ⟨by simp [E, indexed_field_of_char_zero], by simpa using hn.trans (hG.le_iterate_of_growth _ _), ten_101⟩
  obtain ⟨a, ha⟩ := exists_rational_imaginary_decomposition hθ x
  have hlo_136 : x ∈ Submodule.span (gen (Empty.elim : Empty → k)) (Set.range fun j : Fin n => θ ^ (j : ℕ)) := by
    rw [ha]
    refine Submodule.sum_mem _ fun j _ => ?_
    have h : (a j : k) * θ ^ (j : ℕ) =
        (⟨(a j : k), SubfieldClass.ratCast_mem _ _⟩ : gen (Empty.elim : Empty → k)) • θ ^ (j : ℕ) := rfl
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨c, hc, hsum⟩ := hT.1.2.2.2.2.2.1 E g₂ Empty (Fin n) Empty.elim (fun j => θ ^ (j : ℕ)) x h_loc_246 h_loc_15819
    hxs hlo_136
  have hq : ∀ j, ∃ q : ℚ, c j = (q : k) := fun j => by
    have h := (hc j).1
    simp only [gen, Set.range_eq_empty, IntermediateField.adjoin_empty, IntermediateField.mem_bot,
      Set.mem_range] at h
    obtain ⟨q, hq⟩ := h
    exact ⟨q, by rw [← hq, eq_ratCast]⟩
  choose q hq using hq
  haveI : Unique (Option Empty) := ⟨⟨none⟩, fun o => by cases o with | none => rfl | some e => exact e.elim⟩
  have hm : ∀ j, ∃ m : ℤ, ((2 ^ G g₂).factorial : ℚ) * q j = m ∧
      m.natAbs ≤ (2 ^ G g₂).factorial * 2 ^ (G g₂ + 1) := fun j => by
    refine exists_factorial_multiple (σ := Option Empty) (K := k) ?_
    have h : (fun o : Option Empty => o.elim (c j) E.y) = fun _ => ((q j : ℚ) : k) := by
      funext o
      cases o with
      | none => exact hq j
      | some e => exact e.elim
    rw [← h]
    exact (hc j).2
  choose m hm1 par_101 using hm
  refine ⟨m, ?_, par_101⟩
  have hsum' : x = ∑ j : Fin n, (c j : k) * θ ^ (j : ℕ) := hsum
  rw [hsum', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hq j, ← mul_assoc]
  congr 1
  have h := congrArg (fun t : ℚ => (t : k)) (hm1 j)
  push_cast at h
  exact h

theorem card_support_le_of_homogeneous {r g : ℕ} (p : MvPolynomial (Fin (r + 1)) k) (hp : p.totalDegree ≤ g) :
    p.support.card ≤ (g + 1) ^ (r + 1) := by
  classical
  have hle : ∀ α ∈ p.support, ∀ i, α i ≤ g := fun α hα i => by
    refine le_trans ?_ ((le_totalDegree hα).trans hp)
    by_cases hi : α i = 0
    · omega
    · exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hi)
  let f : (Fin (r + 1) →₀ ℕ) → (Fin (r + 1) → Fin (g + 1)) := fun α i => ⟨min (α i) g, by omega⟩
  calc p.support.card ≤ (Finset.univ : Finset (Fin (r + 1) → Fin (g + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun α hα β hβ h => by
          ext i
          have h1 := congrArg (fun t => (t i : ℕ)) h
          simp only [f] at h1
          have := hle α hα i
          have := hle β hβ i
          omega
    _ = (g + 1) ^ (r + 1) := by simp

theorem specialise_option_monomial {r : ℕ} (θ : k) (j : ℕ) (α : Fin (r + 1) →₀ ℕ) (c : ℤ) :
    aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X)
        (monomial (Finsupp.single none j + α.mapDomain some) c : MvPolynomial (Option (Fin (r + 1))) ℤ) =
      monomial α ((c : k) * θ ^ j) := by
  have h : (monomial (Finsupp.single none j + α.mapDomain some) c : MvPolynomial (Option (Fin (r + 1))) ℤ) =
      C c * X none ^ j * rename some (monomial α 1) := by
    rw [rename_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_one, mul_one]
  rw [h, map_mul, map_mul, aeval_rename, map_pow, aeval_C, aeval_X]
  have h2 : ((fun o : Option (Fin (r + 1)) => o.elim (C θ) X) ∘ some) = (X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) := rfl
  rw [h2, aeval_monomial, map_one, one_mul, Option.elim, eq_intCast,
    ← map_intCast (C : k →+* MvPolynomial (Fin (r + 1)) k), ← C_pow, monomial_eq, C_mul]

end intermediate_field_bound_of_growth_duality

open intermediate_field_bound_of_growth_duality in
theorem number_field_height_criterion : intermediate_field_bound_of_growth_duality := by
  intro G G' blo_104 hT g k _ _ θ r hθ hex hr
  classical
  have hG : Num_100 G := blo_104.1
  set s := genus_iterate_bound G g
  set N := (2 ^ s).factorial
  set M := N * 2 ^ (s + 1)
  set n := finrank ℚ k
  have hn : n ≤ g := finrank_span_le_of_generic_relations hθ hex
  have h1 : 2 ^ s ≤ G^[g + 7] g := hG.two_pow_succ_le_of_scale_separation (i := g + 6) le_rfl
  have h_le_6503 : N ≤ G^[g + 8] g := hG.factorial_mul_exp_pow_le h1
  have hlt : s < G^[g + 7] g := by
    rw [show g + 7 = (g + 6) + 1 from rfl, Function.iterate_succ_apply']
    exact hG.weight_lt_of_boundary_bound _
  have h2 : 2 ^ (s + 1) ≤ G^[g + 8] g := hG.two_pow_succ_le_of_scale_separation (i := g + 7) (by omega)
  have h_le_5587 : M ≤ G^[g + 9] g := hG.mat_101 h_le_6503 h2
  have h_le_5800 : g + (g + 9) ≤ G^[g + 9] g := hG.add_le_iterate_succ_of_le_iterate_2 (g + 9) g
  have h_le_8841 : g * M ≤ G^[g + 10] g := hG.mat_101 (i := g + 9) (by omega) h_le_5587
  have hlo_148 : (g + 1) ^ (r + 1) ≤ G^[g + 10] g := hG.pow_le_span_bounded_monomials (i := g + 9) (by omega) (by omega)
  have h_ne_zero_565 : (g + 1) ^ (r + 1) * (g * M) ≤ G^[g + 11] g := hG.mat_101 hlo_148 h_le_8841
  have h_loc_21002 : g + 99 ≤ G^[99] g := hG.add_le_iterate_succ_of_le_iterate_2 99 g
  have h_loc_18270 : G^[g + 11] g ≤ G' g := by
    refine (hG.iterate_le_jump_2 (n := g + 11) (by omega)).trans ?_
    simpa using blo_104.2 g
  have h_le_6990 : g + (g + 11) ≤ G^[g + 11] g := hG.add_le_iterate_succ_of_le_iterate_2 (g + 11) g
  have h_le_3676 : g + g ≤ G' g := by omega
  refine ⟨N, Nat.factorial_ne_zero _, fun p hpd hph => ?_⟩
  have h_loc_16179 : ∀ α, logHeight₁ (p.coeff α) ≤ g := by
    intro α
    by_cases hα : α ∈ p.support
    · refine le_trans ?_ hph
      exact Finset.single_le_sum (f := fun β => logHeight₁ (p.coeff β)) (fun β _ => zero_le_logHeight₁ _) hα
    · rw [notMem_support_iff.1 hα, logHeight₁_zero]
      positivity
  choose m hm hmb using fun α => exists_bounded_integral_coordinates hG hT hθ hex (h_loc_16179 α)
  let q : MvPolynomial (Option (Fin (r + 1))) ℤ :=
    ∑ α ∈ p.support, ∑ j : Fin n, monomial (Finsupp.single none (j : ℕ) + α.mapDomain some) (m α j)
  refine ⟨q, ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun α hα => ?_)
    refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    have h1 := le_totalDegree hα
    have h2 := j.isLt
    simp only [id] at h1 ⊢
    omega
  · show iterated_polynomial_size q ≤ 2 ^ G' g
    calc iterated_polynomial_size q ≤ ∑ α ∈ p.support, ∑ j : Fin n, (m α j).natAbs :=
          (polynomial_size_sum_le_1 _ _).trans (Finset.sum_le_sum fun α _ => (polynomial_size_sum_le_1 _ _).trans
            (Finset.sum_le_sum fun j _ => (polynomial_size_monomial_le _ _).le))
      _ ≤ ∑ _α ∈ p.support, ∑ _j : Fin n, M := Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => hmb α j
      _ = p.support.card * (n * M) := by simp
      _ ≤ (g + 1) ^ (r + 1) * (g * M) := Nat.mul_le_mul (card_support_le_of_homogeneous p hpd) (Nat.mul_le_mul_right _ hn)
      _ ≤ G' g := h_ne_zero_565.trans h_loc_18270
      _ ≤ 2 ^ G' g := Nat.lt_two_pow_self.le
  · show aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X) q = C (N : k) * p
    have hα : ∀ α, ∑ j : Fin n, monomial α ((m α j : k) * θ ^ (j : ℕ)) = monomial α ((N : k) * p.coeff α) :=
      fun α => by rw [hm α, map_sum]
    simp only [q, map_sum, specialise_option_monomial, hα]
    conv_rhs => rw [p.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [C_mul_monomial]

end Corollaries_1.LogCotangent_1
