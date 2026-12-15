import P.IsNonzeroModPrime_M82881

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

section Blocks
open Ari_102.PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Dg : CommonMeasureFamily W} [W.IsDense] (S : DerivationEmbeddingInvariance Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
include ok

private theorem smul_glued_coordinate {m : ℕ} (ι : ℕ ↪ ℕ) (g : PrimeLocalAnalysis.residue_coordinate_space) {a : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : matrix_absolute_value_condition_1 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change a i) = S.G (recursive_weight_bound U) (m + 1) i (prime_power_lift_condition_reindex g (exists_valuation_comparison_family ι a)) := by
  rw [S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg a i), S.gluing_component_eq_comparison ok.pf ha hi, (S.equivariant_filtration_of_le ok.pf hi).eqv g _ (uniformization_of_residue_condition ha)]

private theorem block_witt_pairing_eq_zero {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : WeightedIrreducibilityBounds p m} {N' : WeightedIrreducibilityBounds p m'}
    (hN : weighted_bound_condition N) (hN' : weighted_bound_condition N') : matrix_family_bilinear_form (S.blo_106 (recursive_weight_bound U) lam ι N) (S.blo_106 (recursive_weight_bound U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.witt_lift_supported_on_prime_indices ok hN
  let ⟨_, _, finset_condition_4⟩ := S.witt_lift_supported_on_prime_indices ok hN'
  PrimeLocalAnalysis.bilinear_eq_zero_of_disjoint_support (disjoint_of_disjoint_embedding_ranges h _ _ _ _) (S.witt_lift_supported_on_prime_indices ok hN).1 on finset_condition_4

variable [NeZero p]

private theorem truncated_valuation_witness {m n : ℕ} (hm : m < n) {L : characteristic_locus → ZMod (p ^ n)} (hL : siegel_uniformization_1 fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (recursive_weight_bound U) (m + 1) (i + 1) (PrimeLocalAnalysis.dist_le_of_rare_residue_error p (m + 1) ∘ L) =
      S.exists_simultaneous_valuation_witness (recursive_weight_bound U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.eval_single_eq_coordinate ok.pf hL, ← S.filtration_up_trans (Nat.succ_le_succ hi) hm]

private def residue_coordinate_data {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → characteristic_locus → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : siegel_uniformization_1 fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : PrimeLocalAnalysis.residue_coordinate_space)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, prime_power_lift_condition_reindex g (PrimeLocalAnalysis.exists_geometric_bound_of_generators (p ^ (j β + 1)) (ι β (Bool.toNat b))) = PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1) ∘ E (β, b))
    (Ω : σ → Fin_101.{0} (padic_matrix_set_transform p)) (X : ∀ β, EquivariantPrimeFamily (j β) (Ω β) (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)))
    (φ : ∀ β, (Ω β).toint_102.Hom W.M.toint_102) (hφ : ∀ β, Fin_101.is_measure_preserving (φ β))
    (e : ∀ β N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators (φ β) (hφ β Unit) ((X β).ζ N) = S.blo_106 (recursive_weight_bound U) lam (ι β) N) :
    ResidueMeasureFamily (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) n) (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) j E :=
  have val : ∀ β N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.ratio_multiplier_eq g)) Unit) ((X β).ζ N) =
      g • S.blo_106 (recursive_weight_bound U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), eta_100 := fun β => (hφ β).comp (W.ratio_multiplier_eq g)
    ske_100 := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', bilinear_form_smul_invariant_1]
      exact block_witt_pairing_eq_zero S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    residue_index_condition := fun β y i hi => by
      rw [val β _ (.inl (homogeneous_base_change_fg _ _)), smul_glued_coordinate S ok _ g (linear_combination_absolute_value _) (Nat.succ_le_succ hi),
        ← truncated_valuation_witness S ok (hj β) (uniformization_linear_combination_1 hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [exists_valuation_comparison_family, form_add_period, gram_form_smul, gram_single_eq, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        PrimeLocalAnalysis.residue_reduction_add (hj β), PrimeLocalAnalysis.reduce_prime_pow_mul (hj β), Z, X]
    rational_field_element := fun β i hi => by
      rw [val β _ (.inl (homogeneous_base_change_fg _ _)), smul_glued_coordinate S ok _ g second_absolute_value_condition (Nat.succ_le_succ hi),
        ← truncated_valuation_witness S ok (hj β) (uniformization_true hE β) hi, exists_valuation_comparison_family, gram_single_eq, ← hg β true, Bool.toNat_true] }

end Blocks

section Action
variable {p : ℕ} [Fact p.Prime]

private theorem lifted_field_basis_of_witt (z : witt_vector_ring p) : IntegralDifferentialBasis (residue_basis_matrix z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [residue_basis_matrix] at this

private theorem lifted_field_basis_witt_row {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : witt_vector_ring p) :
    IntegralDifferentialBasis (witt_coordinate_row β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [witt_coordinate_row] at this

private def exists_independent_subfamily_span_eq {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0

private theorem residue_basis_mul_eq_witt_row {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : witt_vector_ring p) :
    residue_basis_matrix z * (exists_independent_subfamily_span_eq β).map (Int.cast : ℤ → witt_vector_ring p) = witt_coordinate_row β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, residue_basis_matrix, witt_coordinate_row, exists_independent_subfamily_span_eq, h]

private theorem sum_basis_coordinates {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ) (Z : σ × Bool → characteristic_locus → ZMod q)
    (b : Bool) (ω : characteristic_locus) : ∑ α, ((exists_independent_subfamily_span_eq β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [exists_independent_subfamily_span_eq]

end Action

theorem prime_modular_criterion : modular_prime_hypothesis := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree polynomial_bound_of_height_one ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := exists_reindex_disjoint_dependencies hj hE
  choose Ω X φ hφ e using fun β => S.indexed_lift_measure_bound hU hI ok (j β) (ι β)
  refine ⟨residue_coordinate_data S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨coordinate_values, h_loc_11991⟩ := full (j β)
  obtain ⟨c, hc⟩ := polynomial_bound_of_height_one (j β) coordinate_values (ι β) (Ω β) (X β) (φ β) (hφ β) h_loc_11991 (e β) z
  have int_109 : siegel_uniformization_1 fun ω α => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1) (E α ω) := uniformization_reduce_pow hE fun _ => hj β
  have h_loc_7251 : siegel_uniformization_1 fun ω b => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1) (E (β, b) ω) :=
    int_109.comp (PrimeLocalAnalysis.prime_condition_of_surjective (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have h_loc_7363 : ∀ b ω, binary_residue_family (exists_valuation_comparison_family (ι β) (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p (j β))) (exists_valuation_comparison_family (ι β) (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p (j β))) 0 b (g.1.symm ω) =
      PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [binary_residue_family, exists_valuation_comparison_family, PrimeLocalAnalysis.gram_single_eq] using this
  have hV0 : siegel_uniformization_1 fun ω b => binary_residue_family (exists_valuation_comparison_family (ι β) (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p (j β))) (exists_valuation_comparison_family (ι β) (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p (j β))) 0 b ω := by
    convert h_loc_7251.prime_power_lift_condition_reindex g⁻¹ using 1
    funext ω b
    simp [← h_loc_7363, Equiv.Perm.inv_def]
  have rhs : ξ E (witt_coordinate_row β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • coordinate_values (binary_residue_family (exists_valuation_comparison_family (ι β) (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p (j β))) (exists_valuation_comparison_family (ι β) (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p (j β))) 0) (residue_basis_matrix z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (witt_coordinate_row β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = coordinate_values (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1) (E α ω)) (witt_coordinate_row β z) (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ coordinate_values hξ h_loc_11991 E (witt_coordinate_row β z) hE (lifted_field_basis_witt_row β z) trivial).symm
      _ = coordinate_values (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1) (E α ω)) (residue_basis_matrix z * (exists_independent_subfamily_span_eq β).map (Int.cast : ℤ → witt_vector_ring p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [residue_basis_mul_eq_witt_row]
      _ = coordinate_values (fun b ω => ∑ α, ((exists_independent_subfamily_span_eq β b α : ℤ) : ZMod (p ^ (j β + 1))) * PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1) (E α ω))
          (residue_basis_matrix z) (Pi.single ((), Fin.last (j β)) 1) :=
          (h_loc_11991.2.pull _ _ _ _ int_109 (by convert h_loc_7251 using 1; funext ω b; exact sum_basis_coordinates β (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1) (E α ω)) b ω) (lifted_field_basis_of_witt z)).symm
      _ = coordinate_values (fun b => prime_power_lift_condition_reindex g (binary_residue_family (exists_valuation_comparison_family (ι β) (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p (j β))) (exists_valuation_comparison_family (ι β) (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p (j β))) 0 b))
          (residue_basis_matrix z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (sum_basis_coordinates β (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (j β + 1) (E α ω)) b ω).trans (h_loc_7363 b ω).symm
      _ = _ := (h_loc_11991.2.modular_action_equivariance _ _ _ g hV0 (lifted_field_basis_of_witt z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have mab_100 := (square_corner_bounds_map_iff (W.ratio_multiplier_eq g)).2 (hD x hx)
  rw [induced_map_units_smul (W.ratio_multiplier_eq g), map_lie_weight_condition _ _ (W.ratio_multiplier_eq g)] at mab_100
  beta_reduce
  rw [rhs]
  exact mab_100

end w_arith.AllDegreesForm_1.ExactFibreBounds
