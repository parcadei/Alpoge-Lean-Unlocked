module
public import P.PairCoordinateInjective_M82874
public import P.ConstantSquareCornerBounds_M88703
public import P.PadicApproximationEstimate_M31082

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularAverages

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12

section ParameterFamilyControl

variable {Pl h_arg_11590 σ : Type} (e : endpoint_order_condition Pl h_arg_11590 σ)

def PlaneCurveAtInfinity (q : σ → ℕ) : Pl ⊕ h_arg_11590 → Type
  | Sum.inl π => Box fun i : Fin 2 => q (pair_coordinate e π i)
  | Sum.inr i => ZMod (q (e (Sum.inr i)))

instance PlaneCurveAtInfinity.fintype_box_or_residue (q : σ → ℕ) [∀ α, NeZero (q α)] : ∀ x, Fintype (PlaneCurveAtInfinity e q x)
  | Sum.inl _ => inferInstanceAs (Fintype (Box _))
  | Sum.inr _ => inferInstanceAs (Fintype (ZMod _))

def split (q : σ → ℕ) (X : Box q) : ∀ x, PlaneCurveAtInfinity e q x
  | Sum.inl π => fun i => X (pair_coordinate e π i)
  | Sum.inr i => X (e (Sum.inr i))

private theorem split_injective (q : σ → ℕ) : Function.Injective (split e q) := by
  intro X X' h
  funext α
  obtain ⟨y, rfl⟩ := e.surjective α
  rcases y with ⟨π, i⟩ | i
  · have h1 : (fun i => X (pair_coordinate e π i)) = fun i => X' (pair_coordinate e π i) := congrFun h (Sum.inl π)
    exact congrFun h1 i
  · exact congrFun h (Sum.inr i)

private theorem split_modulus_apply (q : σ → ℕ) [∀ α, NeZero (q α)] (x : Pl ⊕ h_arg_11590) :
    Fintype.card (PlaneCurveAtInfinity e q x) =
      Sum.elim (fun π => ∏ i : Fin 2, q (pair_coordinate e π i)) (fun i => q (e (Sum.inr i))) x := by
  rcases x with π | i
  · show Fintype.card (Box fun i : Fin 2 => q (pair_coordinate e π i)) = _
    simp [Fintype.card_pi, ZMod.card]
  · show Fintype.card (ZMod (q (e (Sum.inr i)))) = _
    simp [ZMod.card]

theorem split_bijective [Fintype σ] [Fintype Pl] [Fintype h_arg_11590] [DecidableEq (Pl ⊕ h_arg_11590)] (q : σ → ℕ)
    [∀ α, NeZero (q α)] : Function.Bijective (split e q) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨split_injective e q, ?_⟩
  rw [Fintype.card_pi, Fintype.card_pi]
  simp only [split_modulus_apply, ZMod.card]
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

theorem distinct_coordinate_moduli_aux [Fintype σ] [DecidableEq σ] [Fintype Pl] [Fintype h_arg_11590] [DecidableEq (Pl ⊕ h_arg_11590)] (q : σ → ℕ)
    [∀ α, NeZero (q α)] {X : characteristic_locus → Box q} (hX : siegel_uniformization_1 X) : siegel_uniformization_1 fun o => split e q (X o) :=
  Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.ofBijective _ (split_bijective e q))

end ParameterFamilyControl

section dyadic_multivariate_degree_condition

variable {Pl h_arg_11590 σ : Type} (e : endpoint_order_condition Pl h_arg_11590 σ)

private theorem eq_of_pairing_eq {w : com_125.FlatUltrafilterModel} {A B : w.A.M.F} (hA : matrix_family_bilinear_form A A = matrix_family_bilinear_form A B) (hB : matrix_family_bilinear_form B A = matrix_family_bilinear_form B B) :
    A = B := by
  have h1 : matrix_family_bilinear_form A B = matrix_family_bilinear_form B A := by unfold matrix_family_bilinear_form; rw [dist_comm]; ring
  have h_loc_18478 : matrix_family_bilinear_form A A = isi_100 A ^ 2 := by unfold matrix_family_bilinear_form; simp
  have h_loc_20404 : matrix_family_bilinear_form B B = isi_100 B ^ 2 := by unfold matrix_family_bilinear_form; simp
  have hAB : matrix_family_bilinear_form A B = (isi_100 A ^ 2 + isi_100 B ^ 2 - dist A B ^ 2) / 2 := rfl
  have hd : dist A B ^ 2 = 0 := by nlinarith
  exact dist_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hd)

private theorem finset_sum_mem_cone {w : com_125.FlatUltrafilterModel} {K : Set w.A.M.F} (hK : AdditivePairingCone K) {ι : Type} (s : Finset ι)
    (u : ι → w.A.M.F) (hu : ∀ i ∈ s, u i ∈ K) : prime_power_fiber_scaling_finset_sum s u ∈ K := by
  unfold prime_power_fiber_scaling_finset_sum
  have key : ∀ l : List ι, (∀ i ∈ l, u i ∈ K) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => intro _; exact hK.zero
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact hK.box _ (h a (by simp)) _ (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.mp hi)

private theorem pair_coordinate_eval {Q : σ → ℕ} (u : ℤ) (Y : Box Q) (π : Pl) (i : Fin 2) :
    (variable_change_equiv.finite_polynomial_system_estimate u (fun i => Y (pair_coordinate e π i)) i : ZMod (Q (pair_coordinate e π i))) =
      e.finite_polynomial_system_estimate u Y (pair_coordinate e π i) := by
  show variable_change_equiv.translate_box u (fun i => Y (pair_coordinate e π i)) i = e.translate_box u Y (e (Sum.inl (π, i)))
  unfold endpoint_order_condition.translate_box
  rw [e.symm_apply_apply]
  fin_cases i
  · rfl
  · rfl

private theorem not_torus_of_inr (i : h_arg_11590) : ¬ e.torus_realization_condition (e (Sum.inr i)) := by
  rintro ⟨π, h⟩
  have := e.injective h
  simp at this

end dyadic_multivariate_degree_condition

section h_arg_13628


variable {w : com_125.FlatUltrafilterModel} {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ]
  [DecidableEq (Pl ⊕ h_arg_11590)] (e : endpoint_order_condition Pl h_arg_11590 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)]

def commuting_nilpotent_derivation_reduction (J : ∀ α, Inv_100 w (ZMod (Q α))) (u : ℤ) : ∀ x, Inv_100 w (PlaneCurveAtInfinity e Q x)
  | Sum.inl π => siegel_family_product variable_change_equiv (fun i => J (pair_coordinate e π i)) u
  | Sum.inr i => J (e (Sum.inr i))

theorem split_coordinatewise (J : ∀ α, Inv_100 w (ZMod (Q α))) (u : ℤ) (X : characteristic_locus → Box Q) (hX : siegel_uniformization_1 X) :
    (siegel_family_product e J u).Y X = (Inv_100.wei_100 (commuting_nilpotent_derivation_reduction e J u)).Y fun o => split e Q (X o) := by
  set S : characteristic_locus → Box Q := fun o => e.finite_polynomial_system_estimate u (X o) with h_loc_17124
  have hS : siegel_uniformization_1 S := FiniteIndexData.uniformization_comp_1 (e.prime_system_estimate u) X hX
  have hSc := (Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := fun α o => S o α)).mp hS
  set x : σ → w.A.M.F := fun α => (J α).Y fun o => S o α with h_arg_1444
  have hN : ∀ α, mem_polar_cone_1 (x α) ∧ bou_100 (fun o => S o α) (x α) := fun α =>
    ⟨mem_polar_cone_of_action_eq_zero ((J α).mean _ (hSc.1 α)), (J α).fix _ (hSc.1 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := Ari_102.PrimeLocalAnalysis.exists_pairing_cone_subset_polar hSc.2 hN
  set g : Pl ⊕ h_arg_11590 → w.A.M.F :=
    Sum.elim (fun π => prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin 2 => x (pair_coordinate e π i)) (fun i => x (e (Sum.inr i)))
    with h_arg_11927
  have hL : (siegel_family_product e J u).Y X = prime_power_fiber_scaling_finset_sum Finset.univ x := rfl
  have hR : (Inv_100.wei_100 (commuting_nilpotent_derivation_reduction e J u)).Y (fun o => split e Q (X o)) = prime_power_fiber_scaling_finset_sum Finset.univ g := by
    show prime_power_fiber_scaling_finset_sum _ _ = prime_power_fiber_scaling_finset_sum _ _
    apply Ari_102.PrimeLocalAnalysis.finset_sum_character_congr_1
    intro y _
    rcases y with π | i
    · show prime_power_fiber_scaling_finset_sum Finset.univ (fun i : Fin 2 =>
          (J (pair_coordinate e π i)).Y fun o => variable_change_equiv.finite_polynomial_system_estimate u (fun i => X o (pair_coordinate e π i)) i) = _
      apply Ari_102.PrimeLocalAnalysis.finset_sum_character_congr_1
      intro i _
      show (J (pair_coordinate e π i)).Y _ = (J (pair_coordinate e π i)).Y _
      congr 1
      funext o
      exact pair_coordinate_eval e u (X o) π i
    · show (J (e (Sum.inr i))).Y _ = (J (e (Sum.inr i))).Y _
      congr 1
      funext o
      exact (e.box_update_apply_of_inactive u (X o) _ (not_torus_of_inr e i)).symm
  rw [hL, hR]
  have h_loc_8429 : ∀ y, g y ∈ K := by
    intro y
    rcases y with π | i
    · exact finset_sum_mem_cone hK _ _ fun i _ => hxK _
    · exact hxK _
  have hAK : prime_power_fiber_scaling_finset_sum Finset.univ x ∈ K := finset_sum_mem_cone hK _ _ fun i _ => hxK i
  have hBK : prime_power_fiber_scaling_finset_sum Finset.univ g ∈ K := finset_sum_mem_cone hK _ _ fun y _ => h_loc_8429 y
  have key : ∀ z ∈ K, matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum Finset.univ x) = matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum Finset.univ g) := by
    intro z hz
    rw [Ari_102.PrimeLocalAnalysis.PrimeAverages.polar_family_comparison_1 hK hz (fun i _ => hxK i),
      Ari_102.PrimeLocalAnalysis.PrimeAverages.polar_family_comparison_1 hK hz (fun y _ => h_loc_8429 y)]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    show _ = matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin 2 => x (pair_coordinate e π i))
    rw [Ari_102.PrimeLocalAnalysis.PrimeAverages.polar_family_comparison_1 hK hz (fun i _ => hxK _)]
    rfl
  exact eq_of_pairing_eq (key _ hAK) (key _ hBK)

theorem siegel_product_affine_eval {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (J : ∀ α, Inv_100 w (ZMod (Q α))) (X : characteristic_locus → Box Q) (hX : siegel_uniformization_1 X) :
    (FiniteIndexData.has_100 hν pt t R fun v => siegel_family_product e J (ν v)).Y X =
      (FiniteIndexData.has_100 hν pt t R fun v => Inv_100.wei_100 (commuting_nilpotent_derivation_reduction e J (ν v))).Y fun o => split e Q (X o) := by
  show FiniteIndexData.siegel_family_value hν pt t R _ X = FiniteIndexData.siegel_family_value hν pt t R _ _
  unfold FiniteIndexData.siegel_family_value FiniteIndexData.wei_102
  simp only [split_coordinatewise e J _ X hX]

theorem nilpotent_reduction_complexity_bound {sc : RationalUltrascale} {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ)
    (x : Pl ⊕ h_arg_11590) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hR : 2 * ((t : ℝ) * sc.G + 2) ≤ R) :
    FiniteIndexData.wit_102 (commuting_nilpotent_derivation_reduction e (fun α => (J α).toEquivariantApproximation.toInv_100) u x) (R / t) (2 * sc.e) := by
  have he : 0 ≤ sc.e := sc.ramification_index_pos.le
  rcases x with π | i
  · have h := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteEnumeration_2.padic_approximation_estimate (fun i : Fin 2 => J (pair_coordinate e π i))
      (variable_change_equiv.finite_polynomial_system_estimate u) (variable_change_equiv.prime_system_estimate u) ht (R := R) (by simpa using hR)
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h
    exact h
  · have hG : 0 ≤ (t : ℝ) * sc.G := mul_nonneg t.2 (by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound])
    let g : ZMod (Q (e (Sum.inr i))) → Box fun _ : Unit => Q (e (Sum.inr i)) := fun z _ => z
    have hg : padic_coefficient_condition g := FiniteIndexData.uniform_fibers_of_equiv (Equiv.funUnique Unit _).symm
    have h := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteEnumeration_2.padic_approximation_estimate (fun _ : Unit => J (e (Sum.inr i))) g hg ht (R := R)
      (by simp; linarith)
    intro X hX
    obtain ⟨v, wed_100, hd⟩ := h X hX
    refine ⟨v, wed_100, ?_⟩
    have hY : (FiniteIndexData.exi_108 g hg (Inv_100.wei_100 fun _ : Unit => (J (e (Sum.inr i))).toEquivariantApproximation.toInv_100)).Y X =
        (J (e (Sum.inr i))).toEquivariantApproximation.toInv_100.Y X := by
      show prime_power_fiber_scaling_finset_sum Finset.univ _ = _
      rw [Finset.univ_unique, Ari_102.PrimeLocalAnalysis.finset_sum_character_singleton]
    rw [hY] at hd
    show dist v ((J (e (Sum.inr i))).toEquivariantApproximation.toInv_100.Y X) ≤ 2 * sc.e
    simp at hd
    linarith

end h_arg_13628

end ExtendedRiemannHypothesis_1.ModularAverages
