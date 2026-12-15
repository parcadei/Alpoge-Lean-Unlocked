import P.IndependentResidueFamily_M00897
import P.TendstoOfFlatValuationTransfer_M26148
import P.ExistsIntegralAdjointSeparator_M57244

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.ValuationTower_1.V
open IntermediateField GT ValuedFieldExtensions_6 Set UniformBounds_1 UniformBounds_1.FiniteFieldExtension
open Fintype (card)
theorem algebraic_adjoin_of_dimension_gap (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (pow : UniformBounds_1.differential_span_height_comparison) (vec : UniformBounds_1.scalar_matrix_of_derivation_relations) (associated_valuation : UniformBounds_1.prime_power_valuation_comparison) : UniformBounds_1.local_section_map_property fun k Ω R _ _ _ _ _ r ψ => GeneralType_1 Ω R → ∀ s ≥ r + 4, embedding_family_condition k Ω R (Fin s × Fin r) fun L _ _ _ _ ι =>
    Algebra.IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) L := by
  classical
  intro k Ω R _ _ _ _ _ _ _ _ fg ge r ψ homogeneous_descent_of_ratio_generation gt s hs L _ _ _ _ ι exists_uniform_valuation_bound_of_is_algebraic
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨tendsto_inv_pow_at_top_zero, li, top⟩ := homogeneous_descent_of_ratio_generation
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R fg ge L (Fin s × Fin r) ι exists_uniform_valuation_bound_of_is_algebraic
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    nlinarith)
  obtain ⟨A, dA, -, hA⟩ := (associated_valuation k Ω R fg ge r ψ ⟨tendsto_inv_pow_at_top_zero, li, top⟩ (Fin s) L ι exists_uniform_valuation_bound_of_is_algebraic).2.2 (by rw [Fintype.card_fin]; omega) e
  choose c ν hν hc using hA
  obtain ⟨t, residue_approximation_of_discrete_norm, tb⟩ := transcendence_basis_tower _ top
  have exists_common_period_mod_ideal : t.Finite := (Set.finite_range fun p : Fin r × Fin r => ψ p.1 / ψ p.2).subset fun a h => let ⟨i, j, q⟩ := residue_approximation_of_discrete_norm h; ⟨(i, j), q.symm⟩
  have := exists_common_period_mod_ideal.fintype
  choose u u' hu using fun a : t => residue_approximation_of_discrete_norm a.2
  obtain ⟨D, hD, -⟩ := (exists_homogeneous_of_bounded_polynomial Ω R fg t _ tb).1
  have map_partial_sum : ((↑) : t → R) = fun a => ψ (u a) / ψ (u' a) := funext hu
  have n0 : ∀ i, ψ i ≠ 0 := li.ne_zero
  have key : ∀ δ : Derivation Ω L L, (∀ a ∈ Φ k ψ ι, δ a = 0) → ∀ a, δ a = 0 := fun δ h a => by
    have z := exists_quartic_duplication_matrix ψ ⟨0, tendsto_inv_pow_at_top_zero⟩ n0 ι ((Fin.castLEEmb (by omega)).prodMap (Function.Embedding.refl _)) ind u u' D (map_partial_sum ▸ tb) (fun a b => by rw [← hu]; exact hD.dual a b)
      (fun B μ δ' h' => vec Ω R r ψ B μ δ' gt ge li top h') δ (A.map δ * A⁻¹ :) (fun z => δ (c z) / c z)
      fun z => polynomial_expression_bound_map_of_monomials δ A dA (ι z ∘ ψ) (c z) (ν z) (fun a => h _ (hν z a)) (hc z) fun q => by
        have := congrFun (hc z) ⟨0, tendsto_inv_pow_at_top_zero⟩
        rw [q, zero_smul] at this
        exact (map_ne_zero (ι z)).2 (n0 _) this
    have le : ⨆ i, (ι i).fieldRange ≤ (analytic_comparison_of_trace (AlgHom.id Ω L) δ).exists_bounded_integer_kernel_generators := iSup_le fun i _ ⟨b, hb⟩ => hb ▸ z i b
    exact le (exists_uniform_valuation_bound_of_is_algebraic.1.ge trivial)
  generalize hE : adjoin Ω (Φ k ψ ι : Set L) = E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Ω E).injective
  obtain ⟨S, hS⟩ := fL
  have hS' : adjoin E (S : Set L) = ⊤ := top_unique fun a _ =>
    (adjoin_le_iff (T := (adjoin E (S : Set L)).restrictScalars Ω)).2 (subset_adjoin E (S : Set L)) (hS.ge trivial)
  obtain ⟨w, ws, exists_diagonalizing_matrix⟩ := transcendence_basis_tower _ hS'
  have := (S.finite_toSet.subset ws).fintype
  obtain ⟨D', hD', -⟩ := (exists_homogeneous_of_bounded_polynomial E L ⟨S, hS'⟩ w _ exists_diagonalizing_matrix).1
  refine exists_diagonalizing_matrix.isEmpty_iff_isAlgebraic.1 ⟨fun a => ?_⟩
  have z := key ((D' a).restrictScalars Ω) (fun b hb => (D' a).map_algebraMap ⟨b, hE.le (subset_adjoin Ω _ hb)⟩) a
  have o := hD'.dual a a
  rw [if_pos rfl] at o
  exact one_ne_zero (o.symm.trans z)
theorem arithmetic_descent_of_local_bounds (uniform_points_principle : UniformPoints_1.W.iterate_growth_valuation_restriction_condition) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] {s s' : ℕ} {z : σ → K} (h : UniformPoints_1.V.PolynomialExpressionBound k s z) (l : s ≤ s') : UniformPoints_1.V.PolynomialExpressionBound k s' z :=
  let ⟨a, b, c, θ, d, e⟩ := h; ⟨a.trans l, b, c.trans l, θ, d, ((uniform_points_principle k K _ _ z ![θ] s s').2.1 e).1 l⟩
theorem uniform_points_of_dehomogenization_3 (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) (pow : UniformBounds_1.differential_span_height_comparison) (van_200 : UniformBounds_1.scalar_extension_hypothesis) (uniform_algebraic_bound_of_polynomial_bound : UniformBounds_1.general_type_descent_of_valuation) (associated_valuation : UniformBounds_1.prime_power_valuation_comparison) (vec : UniformBounds_1.scalar_matrix_of_derivation_relations) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (uniform_points_principle : UniformPoints_1.W.iterate_growth_valuation_restriction_condition) (abs_val_form_le : UniformPoints_1.V.valued_field_tower_condition_1) (rev : UniformPoints_1.V.intermediate_field_valuation_principle_3)
    (primrec_homogeneous_vanishing_bound : UniformPoints_1.V.modular_matrix_hypothesis_1) : UniformPoints_1.V.number_field_polynomial_height_condition_6 := by
  obtain ⟨lie_filtration_condition, d1, d2⟩ := abs_val_form_le
  obtain ⟨AnalyticFieldExtensions, v1, v2⟩ := rev
  obtain ⟨CP, p1, p2⟩ := primrec_homogeneous_vanishing_bound
  intro k _ _ s hb Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_loc_11233 tb exists_valuation_comparison_family ge gt sz
  obtain ⟨m, hm, m1, r, ψ, bi, hψ, hg⟩ := hb Ω R τ κ t y D h_loc_11233 tb exists_valuation_comparison_family ge gt
  have := UniformBounds_1.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k Ω
  have cd : card τ + card κ ≤ s := Fintype.card_sum.symm.trans_le sz.1
  have hr : r ≤ lie_filtration_condition (s + m) := (exi_111 (uniform_algebra_bounds_of_dehomogenization Ω R exists_valuation_comparison_family.fg κ y D exists_valuation_comparison_family m).1 bi.2.1 hψ).trans
    (d2 _ Ω R exists_valuation_comparison_family.fg κ y D exists_valuation_comparison_family (arithmetic_descent_of_local_bounds uniform_points_principle (p2 s k Ω R τ κ t y D h_loc_11233 tb exists_valuation_comparison_family ge gt sz).1 (Nat.le_add_right _ _)) m (Nat.le_add_left _ _)).1
  obtain ⟨i, hi, h⟩ := fin exists_homogeneous_of_bounded_polynomial rel pow van_200 uniform_algebraic_bound_of_polynomial_bound associated_valuation h_loc_11233 tb exists_valuation_comparison_family.fg exists_valuation_comparison_family.tb ge hm (range_comp_subset_range _ _) bi hg (N₀ := s + m + (s + card τ + 1) * m + r + 4) (Nat.le_add_left _ _)
    (fun N => AnalyticFieldExtensions (CP (N * N) + CP (N * N) * lie_filtration_condition (CP (N * N) + N))) fun N hN A _ F e B _ _ _ _ j pj => by
      have := UniformBounds_1.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
      refine ⟨algebraic_adjoin_of_dimension_gap exists_homogeneous_of_bounded_polynomial pow vec associated_valuation F Ω R exists_valuation_comparison_family.fg ge r ψ bi gt N (by omega) B j pj, fun D' f' u local_condition_of_not_dvd hu => ?_⟩
      have : Nonempty (Fin N × Fin r) := ⟨⟨0, by omega⟩, ⟨0, bi.1⟩⟩
      have s1 := (p2 (N * N) k Ω R τ κ t y D h_loc_11233 tb exists_valuation_comparison_family ge gt (arithmetic_descent_of_local_bounds uniform_points_principle sz (le_trans (by omega) (Nat.le_mul_self N)))).2 (Fin N × Fin r)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.mul_le_mul_left _ (by omega)) A
      rw [← e] at s1
      replace s1 : UniformPoints_1.V.PolynomialExpressionBound F (CP (N * N)) (Z (fun i : ↥Aᶜ => t i) y j) := s1 B j pj
      generalize Z (fun i : ↥Aᶜ => t i) y j = z at s1 f' hu ⊢
      generalize CP (N * N) = P at s1 ⊢
      have s2 : ∀ i, UniformPoints_1.W.auxiliary_matrix_minor F z (lie_filtration_condition (P + N)) ![u i] := fun i => by
        obtain ⟨g, g', a, a', q⟩ := hu i
        have l : ∀ O : ValuationSubring B, ht z O ^ ((s + card τ + 1) * m) ≤ ht z O ^ (P + N) := fun O => pow_le_pow_right' (one_le_height _ _) (by omega)
        exact q ▸ (d2 _ F B f'.fg _ z D' f' (arithmetic_descent_of_local_bounds uniform_points_principle s1 (Nat.le_add_right P N)) m (by omega)).2 g g' (fun O o => (a O o).mono (l O)) fun O o => (a' O o).mono (l O)
      obtain ⟨p, θ, χ, a1, a2, a3, ⟨φ, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩, iterate_ack_le_higher_ack⟩ := v2 (P + P * lie_filtration_condition (P + N)) F B _ z u (arithmetic_descent_of_local_bounds uniform_points_principle s1 (Nat.le_add_right _ _)) local_condition_of_not_dvd
        (((uniform_points_principle F B _ _ z u _ _).2.1 ((uniform_points_principle F B _ _ z u _ 0).2.2.1 s2).1).1 ((Nat.mul_le_mul_right _ s1.1).trans (Nat.le_add_left _ _)))
      exact ⟨p, θ, φ, χ, fun q => a1 (local_condition_of_not_dvd.1 (q.trans (map_zero _).symm)), a2, a3, le_one_sub_inv_mul, fun O o => ⟨iterate_two_pow_le_ack O o, iterate_ack_le_higher_ack O o⟩⟩
  exact ⟨_, Nat.mul_pos (lt_of_lt_of_le (by omega) (le_iterate_bounded_step _ hm _ _ _)) bi.1, exists_uniform_lattice_bound_1 p1 d1 v1 cd hm m1 hr hi, h⟩
end UniformPoints_1.ValuationTower_1.V
