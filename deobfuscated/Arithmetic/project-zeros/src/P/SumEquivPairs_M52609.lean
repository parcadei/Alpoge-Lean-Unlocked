module

public import P.FilteredNilpotentGenerators_M80369

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularBlocks

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets

section Blocks

variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590]
  [DecidableEq h_arg_11590] (e : endpoint_order_condition Pl h_arg_11590 σ)


variable {w : com_125.FlatUltrafilterModel}

def combine_invariant_families_1 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (F : ∀ α, Inv_100 w (ZMod (Q α))) : ∀ β, Inv_100 w (FilteredNilpotentGenerators e Q β)
  | .inl π => Inv_100.wei_100 fun α => F (inj e π α)
  | .inr i => F (e (Sum.inr i))


theorem sum_measure_apply {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → Inv_100 w Γ) (X : characteristic_locus → Γ) :
    (finite_place_sum_perm_le F).Y X = prime_power_fiber_scaling_finset_sum Finset.univ fun i => (F i).Y X := by
  unfold finite_place_sum_perm_le prime_power_fiber_scaling_finset_sum
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih]
    rfl

omit [DecidableEq σ] [DecidableEq Pl] [DecidableEq h_arg_11590] in
theorem sum_equiv_pairs {M : Type} [AddCommMonoid M] (f : σ → M) :
    ∑ α, f α = ∑ β : Pl ⊕ h_arg_11590, Sum.elim (fun π => ∑ α₂ : finite_residue_type, f (inj e π α₂)) (fun i => f (e (Sum.inr i))) β := by
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1

theorem weighted_box_projection {Q : σ → ℕ} [∀ α, NeZero (Q α)] (F : ∀ α, Inv_100 w (ZMod (Q α))) (X : characteristic_locus → Box Q)
    (hX : siegel_uniformization_1 X) : (Inv_100.wei_100 F).Y X = (Inv_100.wei_100 (combine_invariant_families_1 e F)).Y fun o => rel_index_bound_and_finite_cover e Q (X o) := by
  have hU := (joint_iff_marginals_and_independence (E := fun α o => X o α)).mp hX
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar hU.2 (x := fun α => (F α).Y fun o => X o α)
    fun α => ⟨mem_polar_cone_of_action_eq_zero ((F α).mean _ (hU.1 α)), (F α).fix _ (hU.1 α)⟩
  have wed_100 : ∀ β, (combine_invariant_families_1 e F β).Y (fun o => rel_index_bound_and_finite_cover e Q (X o) β) =
      Sum.elim (fun π => prime_power_fiber_scaling_finset_sum Finset.univ fun α₂ : finite_residue_type => (F (inj e π α₂)).Y fun o => X o (inj e π α₂))
        (fun i => (F (e (Sum.inr i))).Y fun o => X o (e (Sum.inr i))) β := by
    rintro (π | i) <;> rfl
  show prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (F α).Y fun o => X o α) =
    prime_power_fiber_scaling_finset_sum Finset.univ fun β => (combine_invariant_families_1 e F β).Y fun o => rel_index_bound_and_finite_cover e Q (X o) β
  rw [funext wed_100]
  refine hK.sum_character_congr (fun α _ => hmem α) ?_ ?_
  · rintro (π | i) _
    · exact com_125.finset_sum_mem hK _ fun α₂ _ => hmem _
    · exact hmem _
  · intro z hz
    rw [sum_equiv_pairs e]
    refine Finset.sum_congr rfl ?_
    rintro (π | i) _
    · exact (PrimeAverages.polar_family_comparison_1 hK hz fun α₂ _ => hmem _).symm
    · rfl

def residue_class_coordinate (a : ℕ) (Q : σ → ℕ) (π : Pl) (Y : Box (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π))) : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.up π)) :=
  ((Y (.inl ((), 0))).val : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.up π)))

def zmod_equiv_of_eq {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) : ZMod m ≃ ZMod n where
  toFun x := (x.val : ZMod n)
  invFun y := (y.val : ZMod m)
  left_inv x := by
    subst h
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
  right_inv y := by
    subst h
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]

theorem padic_coefficient_condition_comp_equiv {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {f : Γ → Δ}
    (hf : padic_coefficient_condition f) (g : Δ ≃ Δ') : padic_coefficient_condition (g ∘ f) := by
  intro c
  have h1 := hf (g.symm c)
  have h2 : Nat.card {x // (g ∘ f) x = c} = Nat.card {x // f x = g.symm c} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [Equiv.eq_symm_apply])
  rw [h2, ← Fintype.card_congr g, h1]

theorem padic_coefficient_residue (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (π : Pl) :
    padic_coefficient_condition (residue_class_coordinate e a Q π) := by
  have h : residue_class_coordinate e a Q π = zmod_equiv_of_eq (modulus_inj e Q a π (Sum.inl ((), 0))).symm ∘ proj (Sum.inl ((), 0)) := rfl
  rw [h]
  exact padic_coefficient_condition_comp_equiv (padic_coefficient_proj _) _

def induced_siegel_family {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a Q)
    (J' : ∀ α, Inv_100 w (ZMod (e.skew_adjoint_of_hermitian_contraction a Q α))) (h_loc_19163 : ∀ π, Inv_100 w (ZMod (Q (e.lo π)))) : ∀ β, Inv_100 w (place_indexed_type e a Q β)
  | .inl π => add (exi_108 (residue_class_coordinate e a Q π) (padic_coefficient_residue e a Q π) (J' (e.up π)))
      (exi_108 (e₂.box_lower_residue a) (e₂.padic_condition_of_auxiliary_size_bounds (auxiliary_size_bounds_reindex e ha π)) (h_loc_19163 π))
  | .inr i => J' (e (Sum.inr i))


omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590] [DecidableEq h_arg_11590] in
theorem cast_val_roundtrip {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (x : ZMod n) :
    (((x.val : ZMod m)).val : ZMod n) = x := by
  subst h; simp

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590] [DecidableEq h_arg_11590] in
theorem val_cast_of_eq {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (x : ZMod n) :
    ((x.val : ZMod m)).val = x.val := by
  subst h; simp

theorem split_box_upper_coordinate {Q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (π : Pl) (x : Box (e.skew_adjoint_of_hermitian_contraction a Q)) :
    residue_class_coordinate e a Q π (split_box_coordinates e a Q x (.inl π)) = x (e.up π) :=
  cast_val_roundtrip (modulus_inj e Q a π (.inl ((), 0))) (x (e.up π))

theorem split_box_lower_coordinate {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (π : Pl)
    (x : Box (e.skew_adjoint_of_hermitian_contraction a Q)) :
    e₂.box_lower_residue a (split_box_coordinates e a Q x (.inl π) : Box (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π))) = lower_endpoint_residue e a π x := by
  have h1 : ((split_box_coordinates e a Q x (.inl π) : Box (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π))) (e₂.up ())).val = (x (e.up π)).val :=
    val_cast_of_eq (modulus_inj e Q a π (.inl ((), 0))) (x (e.up π))
  have h2 : ((split_box_coordinates e a Q x (.inl π) : Box (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π))) (e₂.lo ())).val = (x (e.lo π)).val :=
    val_cast_of_eq (modulus_inj e Q a π (.inl ((), 1))) (x (e.lo π))
  have h3 : e₂.box_place_index a (split_box_coordinates e a Q x (.inl π) : Box (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π))) () = e.box_place_index a x π := by
    simp only [endpoint_order_condition.box_place_index, h1, h2]
  show ((e₂.box_place_index a (split_box_coordinates e a Q x (.inl π) : Box (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π))) () : ℕ) : ZMod (Q (e.lo π))) = _
  rw [h3]
  rfl

theorem box_lift_estimate {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a Q)
    (J' : ∀ α, Inv_100 w (ZMod (e.skew_adjoint_of_hermitian_contraction a Q α))) (h_loc_19163 : ∀ π, Inv_100 w (ZMod (Q (e.lo π)))) (X' : characteristic_locus → Box (e.skew_adjoint_of_hermitian_contraction a Q))
    (hX' : siegel_uniformization_1 X') : (box_index_data e ha J' h_loc_19163).Y X' = (Inv_100.wei_100 (induced_siegel_family e ha J' h_loc_19163)).Y fun o => split_box_coordinates e a Q (X' o) := by
  have hW : siegel_uniformization_1 fun o => split_box_coordinates e a Q (X' o) := uniformization_comp_1 (PrimeLocalAnalysis.uniform_fibers_of_equiv (shifted_box_fiber_equiv e a Q)) X' hX'
  have hU := (joint_iff_marginals_and_independence (E := fun β o => split_box_coordinates e a Q (X' o) β)).mp hW
  set x : Pl ⊕ h_arg_11590 → w.A.M.F := fun β => (induced_siegel_family e ha J' h_loc_19163 β).Y fun o => split_box_coordinates e a Q (X' o) β with hx
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar hU.2 (x := x)
    fun β => ⟨mem_polar_cone_of_action_eq_zero ((induced_siegel_family e ha J' h_loc_19163 β).mean _ (hU.1 β)), (induced_siegel_family e ha J' h_loc_19163 β).fix _ (hU.1 β)⟩
  have mat_106 : ∀ π, (add (exi_108 (proj (e.up π)) (padic_coefficient_proj _) (J' (e.up π)))
      (exi_108 (lower_endpoint_residue e a π) (padic_condition_of_size_bounds e ha π) (h_loc_19163 π))).Y X' = x (.inl π) := by
    intro π
    show (J' (e.up π)).Y (fun o => X' o (e.up π)) ⊞₂ (h_loc_19163 π).Y (fun o => lower_endpoint_residue e a π (X' o)) =
      (J' (e.up π)).Y (fun o => residue_class_coordinate e a Q π (split_box_coordinates e a Q (X' o) (.inl π))) ⊞₂
        (h_loc_19163 π).Y (fun o => e₂.box_lower_residue a (split_box_coordinates e a Q (X' o) (.inl π) : Box (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π))))
    simp only [split_box_upper_coordinate, split_box_lower_coordinate]
  have hA : prime_power_fiber_scaling_finset_sum Finset.univ (fun π => x (.inl π)) ∈ K := com_125.finset_sum_mem hK _ fun π _ => hmem _
  have hB : prime_power_fiber_scaling_finset_sum Finset.univ (fun i => x (.inr i)) ∈ K := com_125.finset_sum_mem hK _ fun i _ => hmem _
  have h2 := PrimeLocalAnalysis.sum_univ_fin_two ![prime_power_fiber_scaling_finset_sum Finset.univ (fun π => x (.inl π)), prime_power_fiber_scaling_finset_sum Finset.univ (fun i => x (.inr i))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  calc (box_index_data e ha J' h_loc_19163).Y X'
      = prime_power_fiber_scaling_finset_sum Finset.univ (fun π => x (.inl π)) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun i => x (.inr i)) := by
        show (finite_place_sum_perm_le _).Y X' ⊞₂ (finite_place_sum_perm_le _).Y X' = _
        rw [sum_measure_apply, sum_measure_apply]
        congr 1
        · congr 1
          funext π
          exact mat_106 π
    _ = prime_power_fiber_scaling_finset_sum Finset.univ x := by
        rw [← h2]
        refine hK.sum_character_congr ?_ (fun β _ => hmem β) ?_
        · intro j _
          fin_cases j
          · exact hA
          · exact hB
        · intro z hz
          rw [Fin.sum_univ_two, Fintype.sum_sum_type]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [PrimeAverages.polar_family_comparison_1 hK hz fun π _ => hmem _, PrimeAverages.polar_family_comparison_1 hK hz fun i _ => hmem _]


end Blocks

end ExtendedRiemannHypothesis_1.ModularBlocks
