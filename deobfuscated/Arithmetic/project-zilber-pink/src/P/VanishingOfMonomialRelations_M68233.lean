import P.AlgebraicRelationOfCofiniteSpecializat_M22251

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralFieldExtensions_4.A
open MvPolynomial Module

theorem graded_domain_degree_bound {e : ℕ} {R : Type} [CommRing R] [Algebra ℂ R] {V : ℕ → Submodule ℂ R} {x : Fin (e + 1) → R} {δ 𝔇 d}
    (h : GradedDomain V x δ 𝔇 d) {a w n : ℕ} (wei_121 : 0 < w) (l : a * w ^ e * (e + 2) ^ (e + 1) ≤ n)
    (b : ∀ k n (f : Fin n → R), (∀ i, f i ∈ V k) → LinearIndependent ℂ f → n ≤ a * (w * k + 1) ^ e) :
    FinitelyGeneratedRelAlgClosedBase x (⨆ k, V k : Submodule ℂ R) n := fun f m => by_contra fun c => by
  letI : Algebra (MvPolynomial (Fin (e + 1)) ℂ) R := (aeval x).toRingHom.toAlgebra
  haveI : IsScalarTower ℂ (MvPolynomial (Fin (e + 1)) ℂ) R := .of_algebraMap_eq fun c => ((aeval x).commutes c).symm
  have r : ∀ K, ∀ k ≤ K, Module.rank ℂ (partialSups V k) ≤ ((k + 1) * (a * (w * K + 1) ^ e) : ℕ) := fun K k l => by
    have o : ∀ k ≤ K, Module.rank ℂ (V k) ≤ (a * (w * K + 1) ^ e : ℕ) := fun k l => rank_le fun s i =>
      (b k _ (fun j => (s.equivFin.symm j).1.1) (fun j => Subtype.property _)
        ((i.comp _ s.equivFin.symm.injective).map' _ (V k).ker_subtype)).trans (by gcongr)
    induction k with
    | zero => rw [partialSups_zero, zero_add, one_mul]; exact o 0 l
    | succ k ih =>
      rw [partialSups_add_one, add_one_mul (k + 1), Nat.cast_add]
      exact (Submodule.rank_add_le_rank_add_rank _ _).trans (add_le_add (ih (by omega)) (o _ l))
  choose k hk using fun i => (Submodule.mem_iSup_of_chain (partialSups V) (f i)).1 ((iSup_partialSups_eq V).ge (m i))
  obtain ⟨K, hK⟩ := (Set.finite_range k).bddAbove
  have li := linearIndependent_smul ((basisMonomials (Fin (e + 1)) ℂ).linearIndependent.comp
    (fun ν : Fin (e + 1) → Fin (K + 1) => Finsupp.equivFunOnFinite.symm fun i => (ν i).1) fun _ _ e => funext fun i =>
      Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) i))
    (Fintype.linearIndependent_iff.2 fun P p => congrFun (by_contra fun n => c ⟨P, n, p⟩ : P = 0))
  have mem : ∀ (ν : Fin (e + 1) → Fin (K + 1)) i, aeval x (monomial (Finsupp.equivFunOnFinite.symm fun i => (ν i).1) (1 : ℂ)) * f i ∈
      partialSups V ((e + 2) * K) := fun ν i => partialSups_le V (k i) (Submodule.comap (LinearMap.mulLeft ℂ _) _)
    (fun j l u m => le_partialSups_of_le V (by
      have := Finset.sum_le_card_nsmul Finset.univ (fun i => (ν i).1) K fun i _ => Nat.le_of_lt_succ (ν i).2
      have := hK ⟨i, rfl⟩
      simp only [Finsupp.degree_eq_sum, Finsupp.equivFunOnFinite_symm_apply_apply, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at *
      linarith) (h.transfer_invariant_valuation_predicate.2.2 _ _ _ (mem_submonoid_of_conjugate_period_lattice h _) _ m)) (hk i)
  have := (LinearIndependent.of_comp (v := fun p : _ × _ => (⟨_, mem p.1 p.2⟩ : partialSups V ((e + 2) * K)))
    (Submodule.subtype _) li).cardinal_le_rank.trans (r _ _ le_rfl)
  rw [Cardinal.mk_fintype, Nat.cast_le, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at this
  refine (Nat.lt_succ_of_le l).not_ge (Nat.le_of_mul_le_mul_left (this.trans ?_) (by positivity))
  calc _ ≤ (e + 2) * (K + 1) * (a * (w * ((e + 2) * (K + 1))) ^ e) := by gcongr <;> nlinarith
    _ = _ := by rw [mul_pow, mul_pow]; ring
theorem exists_lift_of_jacobian_ne_zero {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I] (T : Subalgebra ℂ R) (v : I → R) (h : ∀ m, ∑ i, v i ^ m ∈ T)
    (j : ℕ) : ((Finset.univ.val.map v).map fun a => Polynomial.X - Polynomial.C a).prod.coeff j ∈ T := by
  have k : ∀ n, aeval v (esymm I ℂ n) ∈ T := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    obtain rfl | n0 := eq_or_ne n 0
    · simp
    refine (T.toSubmodule.smul_mem_iff (Nat.cast_ne_zero.2 n0 : (n : ℂ) ≠ 0)).1 ?_
    rw [Subalgebra.mem_toSubmodule, ← map_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_esymm_eq_sum]
    simp only [map_mul, map_sum, map_pow, map_neg, map_one, psum, aeval_X]
    exact mul_mem (pow_mem (neg_mem T.one_mem) _) (sum_mem fun a m => mul_mem (mul_mem (pow_mem (neg_mem T.one_mem) _)
      (ih _ (Finset.mem_filter.1 m).2)) (h _))
  obtain l | l := le_or_gt j (Finset.univ.val.map v).card
  · rw [Multiset.prod_X_sub_C_coeff _ l, ← aeval_esymm_eq_multiset_esymm I ℂ]
    exact mul_mem (pow_mem (neg_mem T.one_mem) _) (k _)
  · nontriviality R
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_multiset_prod_X_sub_C_eq_card _).trans_lt l)]
    exact zero_mem T

theorem vanishing_of_monomial_relations {S : DerivationEmbeddingInvariance} (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (h_arg_3898 : multivariate_polynomial_degree_condition_1) (exists_uniform_witnesses : differential_valuation_polynomial_condition S) : irreducibility_polynomial_measure_condition S := fun n => by
  obtain ⟨c, hc⟩ := cont_diff_and_polynomial_of_linear_generators (.X * 3 ^ n ^ 2 * .X ^ n * (n + 2) ^ (n + 1))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, Polynomial.aeval_X] at hc
  refine ⟨c, fun D Γ M w Ξ Y s 𝔇 β h x _ exi_145 ch dl _ => ?_⟩
  obtain ⟨lv, exists_uniform_length_of_degree_growth⟩ := ch.norm_kronecker_eq_mul
  have exi_119 := lv.2.2.1.trans lv.2.2.2
  have weighted_product_pos_and_bound : ∀ Γ, indexed_polynomial_row.Sig_100 D Γ M → ∃ δ, GradedDomain (invariant_forms_submodule M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) := fun Γ l => by
    obtain ⟨x', δ, a, b⟩ := exists_uniform_witnesses D Γ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.matrix_condition_of_graded_generators, l, exists_uniform_length_of_degree_growth⟩
    exact ⟨δ, (funext fun i => Subtype.ext ((a i).1.trans (dl i).1.symm) : x' = x) ▸ b⟩
  obtain ⟨⟨δ, h_le_1938⟩, _, add_le_mul_add_div⟩ := And.intro (weighted_product_pos_and_bound _ ⟨lv.1, lv.2.1, le_rfl, exi_119⟩) (weighted_product_pos_and_bound _ ⟨lv.1, lv.2.1, exi_119, le_rfl⟩)
  have ext : ∀ {a b : BoundedProductRing D M w}, (∀ y t, eval_inv_action y t a = eval_inv_action y t b) → a = b := fun e => Subtype.ext (funext fun p => e p.1 p.2)
  obtain ⟨wei_121, tez_100, -⟩ := hom_100 ch
  obtain ⟨_, Δ, z, h_loc_13431, em, -⟩ := ch.emb
  have mollify_support_and_fderiv : ∀ N, 0 < N → D.norm_kronecker_eq_mul N ≤ D.norm_kronecker_eq_mul 3 → ∀ k n (f : Fin n → BoundedProductRing D M w), (∀ i, f i ∈ invariant_forms_submodule M w (D.norm_kronecker_eq_mul N) k) →
      LinearIndependent ℂ f → n ≤ Δ * N ^ D.n ^ 2 * (w * k + 1) ^ W.differential_anticommutes_with_action D := fun N is_compatible_lie_extension l k n f m i =>
    em.dim N _ n (fun i => fif_100 (f i)) is_compatible_lie_extension (fun i => (((h_arg_3898 D M w).2.2.2.2 _ l k _).1 (m i)).1) (Fintype.linearIndependent_iff.2
      fun a e => Fintype.linearIndependent_iff.1 i a (ext fun y t => by
        rw [hom h_arg_3898 _ l k _ (sum_mem fun i _ => Submodule.smul_mem _ _ (m i)), map_zero]
        exact mul_eq_zero_of_right _ (by simpa [eval_eq_at_one y.2] using congrFun e y)))
  obtain ⟨I, _, ε, -, ⟨i₀, e₀⟩, f670928⟩ := exi_112 (w := w) cn matrix_reduction_of_auxiliary_bounds h_arg_3898 ⟨lv.1, lv.2.1, exi_119, le_rfl⟩
  have en := (differential_index_le_dimension D).trans exi_145
  have y2 := exists_uniform_length_of_degree_growth.2.1
  refine ⟨Δ * 3 ^ D.n ^ 2 * w ^ W.differential_anticommutes_with_action D * (W.differential_anticommutes_with_action D + 2) ^ (W.differential_anticommutes_with_action D + 1), le_trans ?_ (hc Y y2), fun f _ => graded_domain_degree_bound h_le_1938 wei_121 ?_
    (mollify_support_and_fderiv M lv.1 exi_119) f fun _ => (h_arg_3898 D M w).2.2.1.ge trivial, (⨆ k, invariant_forms_submodule M w (D.norm_kronecker_eq_mul 3) k).toSubalgebra
      (Submodule.mem_iSup_of_mem 0 add_le_mul_add_div.transfer_invariant_valuation_predicate.1) fun a b u v => ?_, fun i => Submodule.mem_iSup_of_mem 1 (add_le_mul_add_div.transfer_invariant_valuation_predicate.2.1 i),
    graded_domain_degree_bound add_le_mul_add_div wei_121 le_rfl (mollify_support_and_fderiv 3 three_pos le_rfl), fun k r m => ?_⟩
  · push_cast
    exact mul_le_mul (mul_le_mul (by gcongr; norm_num) ((pow_le_pow_left₀ w.cast_nonneg tez_100 _).trans
      (pow_le_pow_right₀ (by linarith) en)) (by positivity) (by positivity)) (by exact_mod_cast pow_le_pow (by omega) (by omega) (by omega))
      (by positivity) (by positivity)
  · calc _ = Δ * 1 * w ^ W.differential_anticommutes_with_action D * (W.differential_anticommutes_with_action D + 2) ^ (W.differential_anticommutes_with_action D + 1) * M ^ D.n ^ 2 := by ring
      _ ≤ _ := by gcongr; exact Nat.one_le_pow _ _ three_pos
  · exact ((Submodule.iSup_mul _ _).trans_le (iSup_le fun i => (Submodule.mul_iSup _ _).trans_le (iSup_le fun j =>
      Submodule.mul_le.2 fun a u b v => Submodule.mem_iSup_of_mem _ (add_le_mul_add_div.transfer_invariant_valuation_predicate.2.2 i j a u b v)))) (Submodule.mul_mem_mul u v)
  replace m : r ∈ invariant_forms_submodule M w (D.norm_kronecker_eq_mul M) k := Submodule.span_mono (by exact fun _ ⟨f, a, b⟩ => ⟨f, indexed_polynomial_row.differential_independence_3.analytic_tests_antitone lv.2.2.1 a, b⟩) m
  choose v wed_100 using (f670928 k r m).2
  refine ⟨_, Multiset.mem_map.2 ⟨i₀, Finset.mem_univ_val _, ext fun y t => (wed_100 i₀ y t).trans (e₀ k r m y t)⟩,
    exists_lift_of_jacobian_ne_zero _ v fun j => ?_⟩
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := (f670928 _ _ (pow_mem_graded_piece h_le_1938 m j)).1
  exact (ext fun y t => by simp only [mem_subfield_of_algebraic_sequence, map_sum, map_pow, wed_100] : u = ∑ i, v i ^ j) ▸ Submodule.mem_iSup_of_mem _ u1

end finite_scale_index.IntegralFieldExtensions_4.A
