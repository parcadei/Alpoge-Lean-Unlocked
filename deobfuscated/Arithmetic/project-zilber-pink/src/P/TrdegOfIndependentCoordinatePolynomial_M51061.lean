import P.SymplecticSimilitudeProductTransport_M84563
import P.PolynomialConditionOfAdjointRelation_M74797
import P.AevalRenameOption_M50168
import P.ValueDirectSumGeLogCard_M06560

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.K
open MvPolynomial Finset SiegelGeometry SiegelGeometry.scalar_extension_condition_1 differential_continuity_condition_7.indexed_substitution_condition
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E)
open is_admissible_matrix (analytic_index_space)
open SiegelGeometry.holds_for_admissible_forms (right_index_finset)
open differentiable_map_condition_3 (total_degree_aeval_le_sq)

variable {κ σ ι L : Type} [Field L] [CharZero L]

theorem not_algebraic_independent_of_integer_relation {v : σ → L} {P : MvPolynomial σ ℤ} (h0 : P ≠ 0) (h : aeval v P = 0) : ¬ AlgebraicIndependent ℚ v :=
  fun u => h0 ((u.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero P h)

theorem algebraic_independent_of_relations {v : σ → L} {w : σ → ℂ} (h : ∀ f : MvPolynomial σ ℤ, aeval v f = 0 → aeval w f = 0)
    (u : AlgebraicIndependent ℚ w) : AlgebraicIndependent ℚ v :=
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  (algebraicIndependent_iff.2 fun f a => by_contra fun b => not_algebraic_independent_of_integer_relation b (h f a) u).extendScalars ℚ

theorem polynomial_expression_bound_map_of_monomials {R : ℕ} (h : 1 ≤ R) (i j : σ) : ClosedProjectiveEmbedding (X i - X j) R (2 ^ R) :=
  ((ClosedProjectiveEmbedding.X _).fg_adjoin_and_is_transcendence_basis (ClosedProjectiveEmbedding.X _)).mono h (by rw [one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega))

theorem card_le_of_algebraic_independence [Fintype σ] {v : σ → L} (h : AlgebraicIndependent ℚ v) : Fintype.card σ ≤ total_degree_aeval_le_sq ℚ v := card_independent_le_degree_bound v id h

theorem algebraic_relation_of_cofinite_specializations [Algebra ℂ L] [Fintype κ] {S : κ → ℂ} {R : ℕ} (hR : 1 ≤ R) {I : Finset κ}
    (ite_101 : AlgebraicIndependent ℚ fun l : I => S l) {y : κ → L}
    (t : EvenAutomorphicFunctionConditions R (Sum.elim (fun l : I => S l) S) (Sum.elim (fun l : I => algebraMap ℂ L (S l)) y)) (h : total_degree_aeval_le_sq ℚ y ≤ I.card)
    (i : κ) : y i = algebraMap ℂ L (S i) := by
  have d : ¬ AlgebraicIndependent ℚ fun o : Option I => o.elim (y i) fun l => algebraMap ℂ L (S l) := fun u => by
    have := (card_le_of_algebraic_independence u).trans ((AnalyticFieldExtensions_2.R.degree_le_of_mem_generated_field (g := y) (by
      rintro (_ | l)
      · exact subset_field_generated_by_set _ ⟨i, rfl⟩
      · have := t.2 _ (polynomial_expression_bound_map_of_monomials hR (.inr l.1) (.inl l)) (by simp)
        rw [map_sub, aeval_X, aeval_X, sub_eq_zero] at this
        exact subset_field_generated_by_set _ ⟨l, this⟩)).trans h)
    rw [Fintype.card_option, Fintype.card_coe] at this
    omega
  rw [algebraicIndependent_iff, not_forall] at d
  obtain ⟨G, g⟩ := d
  obtain ⟨g1, g2⟩ := Classical.not_imp.1 g
  have e : (algebraMap ℂ L).comp (aeval fun l : I => S l : _ →ₐ[ℚ] ℂ).toRingHom =
      (aeval fun l : I => algebraMap ℂ L (S l) : _ →ₐ[ℚ] L).toRingHom :=
    ringHom_ext' (Subsingleton.elim _ _) fun l => by simp
  rw [aeval_rename_option_1, ← e, ← Polynomial.eval₂_map, ← Polynomial.aeval_def] at g1
  have al : IsAlgebraic ℂ (y i) := ⟨_, (Polynomial.map_ne_zero_iff (algebraicIndependent_iff_injective_aeval.1 ite_101)).2
    ((map_ne_zero_iff _ (optionEquivLeft ℚ I).injective).2 g2), g1⟩
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ _
    (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible al.isIntegral))
  have := t.1 (X (.inr i) - C c) (by rw [map_sub, aeval_X, aeval_C, hc, Sum.elim_inr, sub_self])
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at this
  exact hc.symm.trans (congrArg _ this.symm)

theorem exists_maximal_degree_family (cut : PolynomialMatrix_4.Q.polynomial_analytic_condition) [Fintype κ] (S : κ → ℂ) {R : ℕ} (hR : ContainsSpecialLinear_1 R) (hκ : Fintype.card κ ≤ R)
    (h : ∀ (L : Type) [Field L] [CharZero L] [Algebra ℂ L] (y : κ → L), EvenAutomorphicFunctionConditions R S y → total_degree_aeval_le_sq ℚ y ≤ total_degree_aeval_le_sq ℚ S) :
    ∃ 𝓔 : Finset (MvPolynomial κ ℤ), (∀ f ∈ 𝓔, ClosedProjectiveEmbedding f (E 5 (E 2 R)) (2 ^ E 5 (E 2 R)) ∧ aeval S f = 0) ∧
      ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∀ f : MvPolynomial κ ℤ, aeval S f = 0 → aeval x f = 0 := by
  obtain ⟨I, ist_101, ite_101, -⟩ := AnalyticFieldExtensions_2.R.exists_integer_basis_of_coeff_bound (k := ℚ) S
  exact cut κ I S Subtype.val (E 2 R) (hR.E 2) (hκ.trans (PolynomialMatrix_4.le_expansion 2 R)) ite_101 fun i => by
    obtain ⟨f, f1, f2, k, map_ring_bifiltration_exp_mul_exp⟩ := automorphic_norm_identity_extension hR ((Fintype.card_subtype_le _).trans hκ) hκ (a := fun l : I => S l) (b := S)
      (j := i) fun L _ _ y t =>
        have := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
        algebraic_relation_of_cofinite_specializations (le_trans (by norm_num) hR) ite_101 t ((h L y (t.comp le_rfl .inr)).trans ist_101.ge) i
    refine ⟨f, fun e => map_ring_bifiltration_exp_mul_exp (by rw [e, map_zero, Polynomial.coeff_zero, map_zero]), f1, ?_⟩
    rw [← f2]
    exact congrArg (aeval · f) (_root_.funext fun o => by cases o <;> rfl)

theorem eval_sum_elim_eq_algebra_map_mul [Fintype ι] {n : ℕ} {u : σ → L} (hu : AlgebraicIndependent ℚ u) (B : ι → L)
    (h : ∀ c : Fin (n + 1) → ι, ¬ AlgebraicIndependent ℚ (Sum.elim (B ∘ c) u)) : ∃ J : Finset ι, J.card ≤ n ∧
      ∀ s : Set L, (∀ i, u i ∈ s) → (∀ c ∈ J, B c ∈ s) → ∀ c, B c ∈ field_generated_by_set ℚ s := by
  obtain ⟨J, -, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := AnalyticFieldExtensions_2.R.exists_integer_basis_of_coeff_bound (k := IntermediateField.adjoin ℚ (Set.range u)) B
  refine ⟨J, not_lt.1 fun v => h _ (hu.sumElim_of_tower (Set.range_subset_iff.2 fun i =>
    ⟨⟨_, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩, rfl⟩) (derivation_coordinate_eq_sum.comp _ (J.equivFin.symm.injective.comp
      (Fin.castLE_injective (Nat.succ_le_of_lt v))))), fun s a b c => generated_field_le_of_subset (Set.union_subset
    (Set.range_subset_iff.2 fun i => subset_field_generated_by_set _ (a i)) (Set.range_subset_iff.2 fun i : J => subset_field_generated_by_set _ (b i i.2)))
      (mem_generated_field_iff_algebraic.2 ?_)⟩
  rw [← IntermediateField.adjoin_adjoin_left]
  exact deriv_eq_sub_base_value c

def exi_200 {r : ℕ} (p : right_index_finset r) : Option (Fin 3 × ι) → Option (analytic_index_space r × ι) :=
  Option.map (Prod.map ![none, some ⟨(p.1.1, p.1.1), le_rfl⟩, some ⟨(p.1.2, p.1.2), le_rfl⟩] id)

theorem root_of_unity_specialization [Algebra ℂ L] [Fintype ι] [Fintype σ] {g r R d N : ℕ} {S : Option (analytic_index_space r × ι) → ℂ} {f : σ → ι}
    (h0 : AlgebraicIndependent ℚ fun i => S (some (none, f i))) (is_compatible_lie_extension : 0 < N) (exists_symplectic_action_with_shift : N ≤ R) (hz : S none ^ N = 1)
    (h1 : ∀ c, ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ ClosedProjectiveEmbedding P R (2 ^ R) ∧ aeval (fun o => S (some (none, o.elim c f))) P = 0)
    (h2 : ∀ o (c : Fin (g + 2) → ι), ∃ P : MvPolynomial (σ ⊕ Fin (g + 2)) ℤ, P ≠ 0 ∧ ClosedProjectiveEmbedding P R (2 ^ R) ∧
      aeval (S ∘ Sum.elim (fun i => some (none, f i)) fun j => some (o, c j)) P = 0) (hd : 1 + d + d ≤ R)
    (h3 : ∀ p : right_index_finset r, p.1.1 ≠ p.1.2 → (∃ c, S (some (some p, c)) ≠ 0) ∧ ∃ t ≠ 0, ∀ c,
      ∃ A Q : MvPolynomial (Option (Fin 3 × ι)) ℤ, ClosedProjectiveEmbedding A d (2 ^ d) ∧ ClosedProjectiveEmbedding Q d (2 ^ d) ∧ aeval (S ∘ exi_200 p) A ≠ 0 ∧
        t * (S (some (some p, c)) * aeval (S ∘ exi_200 p) A) = aeval (S ∘ exi_200 p) Q)
    {y : Option (analytic_index_space r × ι) → L} (h : EvenAutomorphicFunctionConditions R S y) : total_degree_aeval_le_sq ℚ y ≤ Fintype.card σ + (r * g + Fintype.card (right_index_finset r)) := by
  classical
  have hu : AlgebraicIndependent ℚ fun i => y (some (none, f i)) :=
    algebraic_independent_of_relations (fun _ => (h.comp le_rfl fun i => some (none, f i)).int) h0
  obtain ⟨complex_block_matrix, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := eval_sum_elim_eq_algebra_map_mul (n := 0) hu (fun c => y (some (none, c))) fun c v => by
    obtain ⟨P, p0, p1, p2⟩ := h1 (c 0)
    refine not_algebraic_independent_of_integer_relation p0 ((h.comp le_rfl fun o : Option σ => some (none, o.elim (c 0) f)).2 P p1 p2) ?_
    convert v.comp (fun o : Option σ => o.elim (.inl 0) .inr) (by rintro (_ | a) (_ | b) <;> simp) using 1
    exact _root_.funext fun o => by cases o <;> rfl
  choose J shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection using fun p : right_index_finset r => show ∃ J : Finset ι, J.card ≤ (if p.1.1 = p.1.2 then g else 0) + 1 ∧
      (p.1.1 = p.1.2 → ∀ s : Set L, (∀ i, y (some (none, f i)) ∈ s) → (∀ c ∈ J, y (some (some p, c)) ∈ s) →
        ∀ c, y (some (some p, c)) ∈ field_generated_by_set ℚ s) ∧ (p.1.1 ≠ p.1.2 → ∃ c ∈ J, S (some (some p, c)) ≠ 0) by
    split_ifs with e
    · refine (eval_sum_elim_eq_algebra_map_mul hu (fun c => y (some (some p, c))) fun c v => ?_).imp fun J a => ⟨a.1, fun _ => a.2, fun v => absurd e v⟩
      obtain ⟨P, p0, p1, p2⟩ := h2 (some p) c
      refine not_algebraic_independent_of_integer_relation p0 ((h.comp le_rfl _).2 P p1 p2) ?_
      convert v.comp _ (Equiv.sumComm _ _).injective using 1
      exact _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)
    · exact (h3 p e).1.elim fun c a => ⟨{c}, le_rfl, fun v => absurd v e, fun _ => ⟨c, mem_singleton_self c, a⟩⟩
  obtain ⟨w, tez_100, twm_100⟩ : ∃ w : σ ⊕ (Σ p : right_index_finset r, J p) → L, (∀ i, y (some (none, f i)) ∈ Set.range w) ∧
      ∀ p, ∀ c ∈ J p, y (some (some p, c)) ∈ Set.range w := ⟨Sum.elim (fun i => y (some (none, f i)))
    fun q => y (some (some q.1, q.2)), fun i => ⟨.inl i, rfl⟩, fun p c v => ⟨.inr ⟨p, c, v⟩, rfl⟩⟩
  have a0 : y none ∈ field_generated_by_set ℚ (Set.range w) := by
    have := h.2 (X none ^ N - 1) ((((ClosedProjectiveEmbedding.X _).pow _).fg_adjoin_and_is_transcendence_basis (ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer.mono (Nat.zero_le _) le_rfl)).mono (by omega) (by
      rw [one_pow, one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega))) (by simp [hz])
    rw [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at this
    exact mem_generated_field_iff_algebraic.2 (.of_pow is_compatible_lie_extension (this ▸ isAlgebraic_one))
  have a1 := deriv_eq_sub_base_value _ tez_100 fun c v => absurd (card_pos.2 ⟨c, v⟩) (by omega)
  refine (degree_le_card_generators y w ?_).trans ?_
  · rintro (_ | ⟨_ | p, c⟩)
    · exact a0
    · exact a1 c
    by_cases e : p.1.1 = p.1.2
    · exact mul_106 p e _ tez_100 (twm_100 p) c
    obtain ⟨c', c1, c2⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection p e
    obtain ⟨t, t0, t1⟩ := (h3 p e).2
    obtain ⟨A, Q, evr_100, blm_100, def_100, par_102⟩ := t1 c
    obtain ⟨A', Q', d1, d2, d3, analytic_complexity_bound⟩ := t1 c'
    have m : ∀ P : MvPolynomial (Option (Fin 3 × ι)) ℤ, aeval (y ∘ exi_200 p) P ∈ field_generated_by_set ℚ (Set.range w) := aeval_mem_of_integral_coeffs _ (by
      rintro (_ | ⟨i, c⟩)
      · exact a0
      · fin_cases i
        exacts [a1 c, mul_106 _ rfl _ tez_100 (twm_100 _) c, mul_106 _ rfl _ tez_100 (twm_100 _) c])
    have weighted_product_pos_and_bound : ∀ {P : MvPolynomial (Option (Fin 3 × ι)) ℤ}, ClosedProjectiveEmbedding P d (2 ^ d) → ClosedProjectiveEmbedding (rename (exi_200 p) P) d (2 ^ d) :=
      fun v t ρ a b => by rw [aeval_rename]; exact v _ ρ a fun i => b _
    have := h.2 _ (closed_projective_embedding_mono_1 (((((ClosedProjectiveEmbedding.X (some (some p, c))).mul (weighted_product_pos_and_bound evr_100)).mul (weighted_product_pos_and_bound d2)).fg_adjoin_and_is_transcendence_basis (((ClosedProjectiveEmbedding.X (some (some p, c'))).mul
      (weighted_product_pos_and_bound d1)).mul (weighted_product_pos_and_bound blm_100))).mono le_rfl (le_of_eq (by ring))) hd) (by
        simp only [map_sub, map_mul, aeval_X, aeval_rename]
        rw [← par_102, ← analytic_complexity_bound]; ring)
    simp only [map_sub, map_mul, aeval_X, aeval_rename] at this
    rw [sub_eq_zero, mul_assoc, ← eq_div_iff (mul_ne_zero (mt (h.comp le_rfl _).int def_100)
      (mt (h.comp le_rfl _).int (analytic_complexity_bound.symm.trans_ne (mul_ne_zero t0 (mul_ne_zero c2 d3)))))] at this
    rw [this]
    exact div_mem (mul_mem (mul_mem (subset_field_generated_by_set _ (twm_100 p c' c1)) (m _)) (m _)) (mul_mem (m _) (m _))
  · rw [Fintype.card_sum, Fintype.card_sigma]
    refine Nat.add_le_add_left ((sum_le_sum fun p _ => (Fintype.card_coe _).trans_le (shifted_commutator_sandwich_eq_zero p)).trans ?_) _
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
    refine Nat.add_le_add_right (Nat.mul_le_mul_right _ ((card_le_card_of_injOn (fun p => p.1.1) (fun _ _ => mem_univ _)
      fun p a q b e => Subtype.ext (Prod.ext e ?_)).trans_eq (card_fin r))) _
    exact (mem_filter.1 a).2.symm.trans (e.trans (mem_filter.1 b).2)

theorem trdeg_of_independent_coordinate_polynomials (K : Type) [Field K] [Algebra K ℂ] [Countable K] : ∃ s : ℂ, Transcendental K s :=
  not_forall.1 fun h => not_countable_complex ((Algebraic.countable K ℂ).mono fun s _ => h s)

theorem exists_independent_scaled_extension [Fintype σ] {ρ : σ → ℂ} (h : AlgebraicIndependent ℚ ρ) :
    ∃ s : ℂ, AlgebraicIndependent ℚ fun o : Option σ => s * o.elim 1 ρ := by
  have := AnalyticFieldExtensions_2.R.implicit_function_of_invertible_derivative (k := ℚ) (Set.countable_range ρ)
  obtain ⟨s, hs⟩ := trdeg_of_independent_coordinate_polynomials (IntermediateField.adjoin ℚ (Set.range ρ))
  have s0 : s ≠ 0 := fun e => hs (e ▸ isAlgebraic_zero)
  have s1 : s ∈ field_generated_by_set ℚ (Set.range fun o : Option σ => s * o.elim 1 ρ) := subset_field_generated_by_set _ ⟨none, mul_one s⟩
  refine ⟨s, AnalyticFieldExtensions_2.R.algebraic_independent_of_card_le (le_trans (by simp [add_comm]) ((card_independent_le_degree_bound _ id (h.sumElim_of_tower
    (Set.range_subset_iff.2 fun i => ⟨⟨_, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩, rfl⟩)
    ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => s)).2 hs))).trans (AnalyticFieldExtensions_2.R.degree_le_of_mem_generated_field
      (Sum.rec (fun _ => s1) fun i => ?_))))⟩
  rw [Sum.elim_inr, ← mul_div_cancel_left₀ (ρ i) s0]
  exact div_mem (subset_field_generated_by_set _ ⟨some i, rfl⟩) s1

theorem evaluation_via_optional_variable {k : Type} [Field k] [Algebra k ℂ] (z : k) (x : κ → ℂ) (f : MvPolynomial (Option κ) ℤ) :
    aeval x (aeval (fun o : Option κ => (o.elim (C z) X : MvPolynomial κ k)) f) =
      aeval (fun o : Option κ => o.elim (algebraMap k ℂ z) x) f :=
  (comp_aeval_apply _ (aeval x : MvPolynomial κ k →ₐ[k] ℂ).toRingHom.toIntAlgHom f).trans
    (congrArg (aeval · f) (_root_.funext fun o => by cases o <;> simp))

theorem exists_scaled_polynomial_relation [Finite κ] {A : Type} {Y : Set A} {θ : A → κ → ℂ} {p : A} (gen : Y ⊆ F.exists_column_choice_for_det_product Y θ F.Alg_100 p) {ζ : ℂ}
    (hz : ζ ∈ F.Alg_100) : ∃ s ≠ 0, ∀ f : MvPolynomial (Option κ) ℤ, aeval (fun o => o.elim ζ fun k => s * θ p k) f = 0 →
      ∀ T ∈ Y, ∀ t, aeval (fun o => o.elim ζ fun k => t * θ T k) f = 0 := by
  classical
  have : Countable F.Alg_100 := ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype
  have := AnalyticFieldExtensions_2.R.implicit_function_of_invertible_derivative (k := F.Alg_100) (Set.countable_range (θ p))
  have hm := fun k => IntermediateField.subset_adjoin F.Alg_100 _ (Set.mem_range_self (f := θ p) k)
  generalize IntermediateField.adjoin F.Alg_100 (Set.range (θ p)) = K at *
  obtain ⟨s, hs⟩ := trdeg_of_independent_coordinate_polynomials K
  refine ⟨s, fun e => hs (e ▸ isAlgebraic_zero), fun f h T hT t => (evaluation_via_optional_variable (⟨ζ, hz⟩ : F.Alg_100) _ f).symm.trans ?_⟩
  replace h := (evaluation_via_optional_variable (⟨ζ, hz⟩ : F.Alg_100) _ f).trans h
  generalize aeval (fun o : Option κ => (o.elim (C ⟨ζ, hz⟩) X : MvPolynomial κ F.Alg_100)) f = Q at h ⊢
  have h0 := comp_aeval_apply (fun k => Polynomial.X * Polynomial.C (⟨_, hm k⟩ : K))
    ((Polynomial.aeval s).restrictScalars F.Alg_100) Q
  simp only [AlgHom.coe_restrictScalars', map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h0
  have h1 := PolynomialMatrix_4.X.cone_aeval_homogeneous (transcendental_iff.1 hs _ (h0.trans h))
  rw [← sum_homogeneousComponent Q, map_sum]
  refine sum_eq_zero fun n _ => ?_
  have h2 := homogeneousComponent_isHomogeneous n Q
  rw [PolynomialMatrix_4.X.eval_homogeneous_mul_2 h2]
  refine mul_eq_zero_of_right _ ((gen hT).2 (fun τ => aeval (θ τ) (homogeneousComponent n Q)) ⟨n, _,
    h2.map (algebraMap F.Alg_100 ℂ), fun m => by rw [coeff_map]; exact Subtype.prop _,
    _root_.funext fun τ => (eval_map _ _ _).symm⟩ ?_)
  exact (comp_aeval_apply (fun k => (⟨_, hm k⟩ : K)) K.val _).symm.trans (by rw [h1 n, map_zero])

theorem bounded_generated_family_transfer {ζ : ℂ} {Q : MvPolynomial κ ℂ} (h : ∀ m, Q.coeff m ∈ Subfield.closure {ζ}) :
    ∃ b ≠ 0, ∃ f : MvPolynomial (Option κ) ℤ, ∀ x, aeval (fun o : Option κ => o.elim ζ x) f = b * eval x Q := by
  let φ : MvPolynomial (Option κ) ℤ →+* MvPolynomial κ ℂ := (aeval fun o => o.elim (C ζ) X : _ →ₐ[ℤ] _).toRingHom
  have index_weight : ∀ c, X c ∈ φ.range := fun c => ⟨X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap C)).2
    (Set.singleton_subset_iff.2 ⟨X none, by simp [φ]⟩)
  have mono : ∀ m, ∃ b ≠ 0, C b ∈ φ.range ∧ C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
    obtain ⟨u, hu, v, wed_100, w⟩ := Subfield.mem_closure_iff.1 (h m)
    obtain rfl | v0 := eq_or_ne v 0
    · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
    refine ⟨v, v0, xC v wed_100, ?_⟩
    rw [monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
    exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (index_weight i) _)
  obtain ⟨b, exi_122, -, f, evr_100⟩ := sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
    (fun F => ∃ b ≠ 0, C b ∈ φ.range ∧ C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, exi_122, evr_100, blm_100⟩ =>
      ⟨a * b, mul_ne_zero a0 exi_122, by
        rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (C a) (C b), mul_assoc]
        exact ⟨mul_mem evr_100 a1, add_mem (mul_mem evr_100 a2) (mul_mem a1 blm_100)⟩⟩)
    ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
  rw [← Q.as_sum] at evr_100
  exact ⟨b, exi_122, f, fun x => (evaluation_via_optional_variable ζ x f).symm.trans ((congrArg (eval x) evr_100).trans (by rw [map_mul, eval_C]))⟩

end differentiable_function_integral_estimate.K
