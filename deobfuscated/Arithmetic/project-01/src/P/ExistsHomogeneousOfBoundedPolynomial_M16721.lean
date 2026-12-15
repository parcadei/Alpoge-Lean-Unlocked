import P.HomogeneousSumEqModIffAevalEq_M68779
import P.MatrixSubmoduleBoundCombined_M40629

set_option autoImplicit false
namespace ValuedPolynomialAlgebra.LocalPolynomialHeights
open MvPolynomial ValuedFieldExtensions_6 E291425 Matrix ValuedFieldExtensions_3 ArithmeticPolynomials_5 ArithmeticPolynomials_5.C.PolynomialCoefficients_5 w_arith.V.EffectiveForm_1 NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images

theorem weight_add_degree_le (g : ℕ) : T 170 (T (50 * T 8 g) (T 8 g)) ≤ W g := (growth_comp_le le_rfl).trans ((recursive_growth_le _ _).trans (refinement_mono_left (by
  have a := reduced_gram_coordinate_bound (contains_special_linear_growth 8 g)
  have b := Nat.mul_le_mul_right (T 8 g) (show 65536 ≤ T 8 g from contains_special_linear_growth 8 g)
  have c : 65536 ≤ T 8 g := contains_special_linear_growth 8 g
  exact le_trans (by omega) (a.trans_eq (refinement_succ_eq_mul 8 _).symm)) 1))
theorem exists_homogeneous_of_bounded_polynomial (al : alg_of_size_of_invariant_siegel_quot) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (lo : signed_level_compact_cover_criterion) {L κ Λ I : Type} [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype I] {n g : ℕ}
    {D} {w : κ → L} {S : Fin (n + 1) → κ} (lam : Λ → ℚ) (a : I → L) (c : SeparatingLiftFamily ℚ D (w ∘ S)) (h : B.Inv_100 g (w ∘ S) w) (k : card I ≤ g + g)
    (t : ∀ i, AnalyticDomainData ℚ (T 8 g) (w ∘ S) (a i)) : ∃ (U Λ' : Type) (_ : Fintype U) (_ : Fintype Λ') (mu : Λ' → ℚ)
      (u : Option U → Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Λ ⊕ Λ') ℤ) (j : Option U → L),
      card (Option U) + card Λ' ≤ T 6 (T (50 * T 8 g) (T 8 g)) ∧ (∀ β i, Bounded_1 (T 6 (T (50 * T 8 g) (T 8 g))) (u β i)) ∧
      (∀ i, u none i = X (inl i)) ∧ (∀ β, j β ≠ 0 ∧ j β = ev (w ∘ S) (fun l => ((Sum.elim lam mu l : ℚ) : L))
        (of fun a i => pderiv (inl a) (u β i)).det / ev (w ∘ S) (fun l => ((Sum.elim lam mu l : ℚ) : L)) (∏ i, u β i)) ∧
      ∀ (γ : I) (e l : ℕ) (s : Fin l → I), 0 < e → a γ ≠ 0 → EquivariantDomainMap D (a γ) e (sup_coordinate_valuation · fun k => a (s k)) → ∃ k₀, ∀ O, Over ℚ O →
        (∀ β k, j β ^ e * a (s k) / a γ ^ e ∈ O) → O.valuation (j none ^ e * a (s k₀) / a γ ^ e) = 1 ∧ ∀ i, O.valuation (w (S i)) = 1 := by
  classical
  have n1 : n + 1 ≤ g := (Fintype.card_fin _).ge.trans (le_of_add_le_left h.2.1)
  have frame_residual : ∀ i, w (S i) ≠ 0 := fun i => h.1.ne_zero i
  have a0 : ∀ j, Le j (T 0 g) g := fun j => Le.measure_singleton_eq_zero (le_iterate 0 g)
  have level_subgroup_of_matrix_and_polynomial : g + g + (g + g) ≤ T 8 g := flat_local_transfer_1 2 0 (((a0 0).add (a0 0)).add ((a0 0).add (a0 0)))
  have ty : ∀ i, AnalyticDomainData ℚ (T 8 g) (w ∘ S) (w (S i)) := fun i => by
    simpa only [eval_homogeneous_block, map_one, div_one] using analytic_domain_of_eval_ne_zero al h (by omega) lam (bounded_mono_3 (by omega) (bounded_one_mv_polynomial_variable (inl (S i)))) (bounded_mono_3 g.zero_le bounded_one_1) (by simp)
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := lo ℚ L n D _ c (T 8 g) (Finset.univ.image (Sum.elim a (w ∘ S))) ⟨h.1, by
    have := Finset.card_image_le (s := Finset.univ) (f := Sum.elim a (w ∘ S))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
    rw [Fintype.card_fin, Fintype.card_coe]; omega, fun b => by
      obtain ⟨_ | _, -, e⟩ := Finset.mem_image.1 b.2
      exacts [(congrArg (AnalyticDomainData ℚ _ _) e).mp (t _), (congrArg (AnalyticDomainData ℚ _ _) e).mp (ty _)]⟩
  have g_of_lefschetz_and_symmetric_operators : g ≤ T (50 * T 8 g) (T 8 g) := (le_iterate 8 g).trans (le_iterate _ _)
  generalize T (50 * T 8 g) (T 8 g) = d at u1 mem_subfield_of_algebraic_sequence g_of_lefschetz_and_symmetric_operators ⊢
  choose m hm using fun (u : U) i => exists_rational_polynomial_eval ((mem_subfield_of_algebraic_sequence u u.2).2 i) (w ∘ S)
  have d0 : ∀ j, Le j (T 0 d) (d + 1) := fun j => Le.measure_singleton_eq_zero ((Nat.add_le_add_left (show 1 ≤ 65536 by norm_num) d).trans (term_le_fibre_bound 0 _))
  have d1 : ∀ j, Le j (T 0 d) (n + 1) := fun j => (d0 j).hei_100 (by omega)
  have d2 : ∀ j, Le j (T 0 d) (U.card + 1) := fun j => (d0 j).hei_100 (by omega)
  have bound_succ_of_transfer : eval_coordinate_pair D (w ∘ S) = (∏ i, w (S i))⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← det_diagonal]
    exact congrArg det (Matrix.ext fun a i => by rw [of_apply, c.dual, diagonal_apply]; split_ifs with e <;> simp [e])
  have map_mul_epsilon_eq : ∀ {Λ : Type} (lam : Λ → ℚ) (u : Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Λ) ℤ) v,
      (∀ i, ev (w ∘ S) (fun l => (lam l : L)) (u i) = v i) → eval_coordinate_pair D v = ev (w ∘ S) (fun l => (lam l : L))
        (of fun a i => pderiv (inl a) (u i)).det / ev (w ∘ S) (fun l => (lam l : L)) (∏ i, u i) := fun lam u v e => by
    rw [← det_map_div_columns, ← _root_.funext e]
    exact congrArg det (Matrix.ext fun a i => congrArg (· / _) (aev_100 (D a) (c.dual a) lam _))
  refine ⟨U, U × Fin (n + 1) × (Fin (n + 1) → Fin (d + 1)), inferInstance, inferInstance, fun i => m i.1 i.2.1 i.2.2,
    fun β i => β.elim (X (inl i)) fun u => integral_and_residue_independent (fun μ => X (inr (inr (u, i, μ)))) fun l => X (inl l),
    fun β => β.elim (eval_coordinate_pair D (w ∘ S)) fun u => eval_coordinate_pair D fun i => aeval (w ∘ S) (u.1 i), ?_, ?_, fun _ => rfl, ?_, fun γ e l s e0 z r => ?_⟩
  · simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ]
    exact flat_local_transfer_1 5 0 ((d2 _).add (((d2 _).hei_100 (Nat.le_succ _)).mul ((d1 _).mul ((d0 0).pow (d1 0)))))
  · rintro (_ | u) i <;> simp only [Option.elim, integral_and_residue_independent]
    · exact bounded_mono_3 (le_trans (by norm_num) (contains_special_linear_growth 6 d)) (bounded_one_mv_polynomial_variable _)
    refine bounded_mono_3 ?_ (bounded_sum_and_prod_3 fun μ => bounded_mul_add_bounds (bounded_one_mv_polynomial_variable _) (bounded_sum_and_prod_3 fun l => bounded_mono_3 ((mul_one _).trans_le (μ l).2.le) (bounded_pow_of_bounded (bounded_one_mv_polynomial_variable _) _)).2).1
    simp only [Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    exact flat_local_transfer_1 3 0 ((Le.add Le.exists_exponential_counting_parameters ((d1 0).mul (d0 0))).add ((d0 0).pow (d1 0)))
  · rintro (_ | u) <;> simp only [Option.elim]
    · exact ⟨bound_succ_of_transfer.trans_ne (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => frame_residual i)), map_mul_epsilon_eq _ _ _ (eval_homogeneous_block _ _)⟩
    exact ⟨(mem_subfield_of_algebraic_sequence u u.2).1, map_mul_epsilon_eq _ _ _ fun i => (map_residue_expression _ _ _).trans (by simp only [eval_homogeneous_block, eval_renamed_homogeneous_polynomial]; exact hm u i)⟩
  have un : ∀ O, Over ℚ O → (∀ (u : U) k, (eval_coordinate_pair D fun i => aeval (w ∘ S) (u.1 i)) ^ e * a (s k) / a γ ^ e ∈ O) →
      ∀ i, Sum.elim a (w ∘ S) i ≠ 0 → O.valuation (Sum.elim a (w ∘ S) i) = 1 := fun O o p i q => by_contra fun v => by
    have f := fun i => Finset.mem_image_of_mem (Sum.elim a (w ∘ S)) (Finset.mem_univ i)
    obtain ⟨u, b, x⟩ := triple_sub_one_mul_eq_zero O o ⟨_, f i, q, v⟩
    have J := pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 (mem_subfield_of_algebraic_sequence u b).1)) e
    refine (x _ (f (inl γ)) e l _ e0 (fun k => f (inl (s k))) r).not_ge ((le_div_iff₀' J).1 (Finset.sup_le fun k _ =>
      (le_div_iff₀' J).2 ?_))
    have := (O.valuation_le_one_iff _).2 (p ⟨u, b⟩ k)
    rwa [map_div₀, map_mul, map_pow, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 z)) e)] at this
  obtain ⟨k₀, com_109⟩ : ∃ k, a (s k) ≠ 0 := by_contra fun q => by
    obtain ⟨Q, -, p⟩ := symplectic_comparison_of_auxiliary_bounds ℚ L _ _ (T 8 g) _ (w ∘ S) ⟨h.1, by rw [Fintype.card_fin]; omega, ty⟩ {0} fun O o _ =>
      ⟨0, Finset.mem_singleton_self _, un O o (fun u k => by
        rw [not_not.1 (not_exists.1 q k), mul_zero, zero_div]; exact zero_mem _) (inr 0) (frame_residual 0)⟩
    simpa using congrArg constantCoeff (h.1 (show aeval (w ∘ S) (X 0 * Q 0) = aeval (w ∘ S) (1 : MvPolynomial _ ℚ) by simpa using p))
  refine ⟨k₀, fun O o p => ?_⟩
  have v := un O o fun u => p (some u)
  have y : ∀ i, O.valuation (w (S i)) = 1 := fun i => v (inr i) (frame_residual i)
  exact ⟨by simp [bound_succ_of_transfer, map_prod, y, show O.valuation (a γ) = 1 from v (inl γ) z, show O.valuation (a (s k₀)) = 1 from v (inl _) com_109], y⟩

end
end ValuedPolynomialAlgebra.LocalPolynomialHeights
