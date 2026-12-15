module

public import P.ExistsCommonCoordinateIndexing_M98834

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_1

variable (F : Flat) {A B ι : Type}

open Classical in
theorem scaled_pair_locality [Fintype ι] (E : Moc_101 B) :
    (Moc_101.eval_sum_elim_eq_algebra_map_mul fun _ : ι => E).Loc (E.scaled_pair_sum Prod.snd Prod.fst fun o : Option E.L => o.elim 0 E.d) := by
  let n (i : ι) (y : ∀ v, E.X v) : ∀ v, (E.scaled_pair_sum (Prod.snd : ι × B → B) Prod.fst
      fun o : Option E.L => o.elim 0 E.d).X v := Sum.rec y fun _ => i
  let φ (x : ∀ v, (E.scaled_pair_sum (Prod.snd : ι × B → B) Prod.fst fun o : Option E.L => o.elim 0 E.d).X v) :
      ∀ o, (Moc_101.eval_sum_elim_eq_algebra_map_mul fun _ : ι => E).X o :=
    Option.rec (x (.inr none)) fun p => if x (.inr (some p.2)) = p.1 then some (x (.inl p.2)) else none
  have hφ (i y) : φ (n i y) = Moc_101.exists_map_of_aeval_eq_zero_iff (fun _ => E) i y := (Moc_101.configuration_domain_iff _).2
    ⟨rfl, fun j v hj => ite_eq_right hj.symm, fun v => ite_eq_left rfl⟩
  refine Moc_101.Loc.transfer_of_finite_expansion (fun ω => n ω.1) (fun ω => E.T ω.2) (fun ω x => ?_)
    (block_kernel_compatible_forall (Moc_101.eval_sum_elim_eq_algebra_map_mul fun _ : ι => E).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, Moc_101.transfer_sum_apply]) fun ω x y _ h => ?_
  · refine (congrArg _ (sum_indicator_mul_eq _ (E.T ω.2)).symm).trans
      ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((indicator_and _ _).symm.trans (congrArg exists_bounded_eliminant_of_invariant_family (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (v | v)
      exacts [congrFun h.2 v, h.1 v]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · have e : φ x o = φ x' o := by
      rcases o with _ | p
      · exact h' (.inr none) rfl
      · exact congrArg₂ (fun (i : ι) (a : E.X p.2) => if i = p.1 then some a else none)
          (h' (.inr (some p.2)) rfl) (h' (.inl p.2) rfl)
    simp only [e, h o rfl]
  · obtain rfl := (indicator_ne_zero_iff.1 h).trans (hφ _ _)
    exact ((Moc_101.norm_initial_eq (a := fun _ => E) y).trans (Moc_101.extended_norm_restrict E Prod.snd Prod.fst _ (n ω.1 y)).symm).le

def split {n : ℕ} (i : Fin (n + 1)) (ω : Fin (n + 1) → A) : A × (Fin n → A) := (ω i, fun p => ω (i.succAbove p))

theorem split_configuration_product_relation {n : ℕ} (e : Fin (n + 1) → Moc_101 A) (i : Fin (n + 1)) :
    (Moc_101.wei_100 e).labelled_configuration_relation (((e i).mul (Moc_101.wei_100 fun p => e (i.succAbove p))).exi_108 (split i)) := by
  refine (Moc_101.Loc.block_function_transfer (e := Moc_101.wei_100 e) (e' := ((e i).mul (Moc_101.wei_100 fun p => e (i.succAbove p))).exi_108 (split i))
    (fun z => Sum.rec (fun v => z ⟨i, v⟩) fun p => z ⟨i.succAbove p.1, p.2⟩) ?_ (fun _ => 1) (constant_mem_block_submonoid 1)
    (fun ω z => ?_) fun _ z _ => ?_).prime_degree_bounds_map_cast_int_matrix ?_
  · rintro (v | p) x₁ x₂ h
    exacts [h ⟨i, v⟩ rfl, h ⟨i.succAbove p.1, p.2⟩ rfl]
  · exact (Fin.prod_univ_succAbove _ i).trans (one_mul _).symm
  · refine ge_of_eq ((Moc_101.product_family_value (e i) (Moc_101.wei_100 fun p => e (i.succAbove p)) _).trans ?_)
    exact (congrArg _ (Moc_101.product_norm_sum ..)).trans ((Moc_101.product_norm_sum e z).trans (Fin.sum_univ_succAbove _ i)).symm
  · rintro ⟨j, v⟩
    induction j using i.succAboveCases with
    | x => exact Or.inr ⟨.inl v, rfl⟩
    | p p => exact Or.inr ⟨.inr ⟨p, v⟩, rfl⟩

variable [Fintype A] (c : Moc_101 A) (n : ℕ) (l : ℝ)

open Classical in
abbrev homogeneous_gradient_estimate (i : Fin (n + 1)) : Moc_101 (Fin (n + 1) → A) := Moc_101.wei_100 fun p => if p = i then Moc_101.finite_family_of_curried_bounds A else c

abbrev finite_place_height_1 : Moc_101 (A × (Fin n → A)) := (Moc_101.finite_family_of_curried_bounds A).mul (Moc_101.wei_100 fun _ : Fin n => c)

theorem split_configuration_relation (i : Fin (n + 1)) : (homogeneous_gradient_estimate c n i).labelled_configuration_relation ((finite_place_height_1 c n).exi_108 (split i)) := by
  classical
  have h := split_configuration_product_relation (fun p => if p = i then Moc_101.finite_family_of_curried_bounds A else c) i
  simpa only [ite_true, i.succAbove_ne, ite_false] using h

theorem exists_nonzero_gradient_term [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) (i : Fin (n + 1)) : ∃ ω, (homogeneous_gradient_estimate c n i).T ω ≠ 0 := by
  classical
  have h (p : Fin (n + 1)) : ∃ ω x, (if p = i then Moc_101.finite_family_of_curried_bounds A else c).T ω x ≠ 0 := by
    by_cases hp : p = i
    · rw [ite_eq_left hp]
      exact exists_nonzero_transfer_value.imp fun _ => Function.ne_iff.1
    · rw [ite_eq_right hp]
      exact hc.imp fun _ => Function.ne_iff.1
  choose ω x hx using h
  exact ⟨ω, Function.ne_iff.2 ⟨fun v => x v.1 v.2, (prod_ne_zero_iff (s := univ)).2 fun p _ => hx p⟩⟩

abbrev row : FiniteVariableFamily :=
  homogeneous_zero_of_linear_tests l (fun _ : Unit => Moc_101.wei_100 fun _ : Fin (n + 1) => Moc_101.finite_family_of_curried_bounds A) (homogeneous_gradient_estimate c n) fun _ _ => 1

theorem reindexed_difference_ne_zero [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) : (row c n l).T ≠ 0 := by
  have h₁ : (exi_114 l (Moc_101.finite_family_of_curried_bounds _) (homogeneous_gradient_estimate c n 0)).T ≠ 0 := modular_coefficient_ne_zero l (exists_nonzero_gradient_term c n hc 0)
  have h₂ := ((interpolate_congr (Moc_101.integral_data_product fun _ : Fin (n + 1) => A).2 (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _)).trans
    (trace_related_single_one (fun _ : Unit => Moc_101.wei_100 fun _ : Fin (n + 1) => Moc_101.finite_family_of_curried_bounds A) (homogeneous_gradient_estimate c n) () 0)).local_factor_congruence h₁
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h₂
  exact Function.ne_iff.2 ⟨z, right_ne_zero_of_mul ((homogeneous_test_factorization _ _ _ _ z).symm.trans_ne hz)⟩

abbrev coordinate_valuation_transfer : Moc_101 (Fin (n + 1) × (Fin (n + 1) → A)) :=
  ((finite_place_height_1 c n).scaled_pair_sum Prod.snd Prod.fst fun o : Option (finite_place_height_1 c n).L => o.elim 0 (finite_place_height_1 c n).d).exi_108
    fun ω => (ω.1, split ω.1 ω.2)

abbrev finite_variable_family_1 : FiniteVariableFamily := matrix_relation_of_modular_compatibility l (Moc_101.finite_family_of_curried_bounds _) (coordinate_valuation_transfer c n) fun β α => exists_bounded_eliminant_of_invariant_family (β = α.2)

open Classical in
theorem modular_projection_matrix_relation [Fintype ι] [Fintype B] (t : Moc_101 B) (U : Moc_101 (ι × B)) :
    (matrix_relation_of_modular_compatibility l (Moc_101.eval_sum_elim_eq_algebra_map_mul fun _ : Unit => t) U fun β α => if β.2 = α.2 then 1 else 0).labelled_configuration_relation
      (matrix_relation_of_modular_compatibility l t U fun β α => exists_bounded_eliminant_of_invariant_family (β = α.2)) := by
  rw [← transfer_matrix_comparison l (Moc_101.eval_sum_elim_eq_algebra_map_mul fun _ : Unit => t) U (Prod.mk ()) id (k' := fun β α => exists_bounded_eliminant_of_invariant_family (β = α.2))
    fun f => Fintype.sum_equiv (Equiv.uniqueProd B Unit).symm _ _ fun _ => rfl]
  exact (pair_step_of_loc (Moc_101.product_local_component (fun _ : Unit => t) ()) (Moc_101.Loc.exists_root_reflection_matrix U) _).prime_degree_bounds_map_cast_int_matrix

theorem shifted_configuration_relation : (row c n l).labelled_configuration_relation
    ((finite_variable_family_1 c n l).up (-(l * Real.log (Fintype.card (Fin (n + 1) → A))))) := by
  have h : (Moc_101.eval_sum_elim_eq_algebra_map_mul fun i : Fin (n + 1) => (finite_place_height_1 c n).exi_108 (split i)).Loc (coordinate_valuation_transfer c n) :=
    (scaled_pair_locality (finite_place_height_1 c n)).exi_108 fun ω : Fin (n + 1) × (Fin (n + 1) → A) => (ω.1, split ω.1 ω.2)
  exact (matrix_configuration_congr (fun _ => (Moc_101.integral_data_product fun _ : Fin (n + 1) => A).1) (split_configuration_relation c n) _).trans
    (FiniteVariableFamily.labelled_configuration_relation.up ((pair_step_of_loc (Moc_101.Loc.exists_root_reflection_matrix _) h _).prime_degree_bounds_map_cast_int_matrix.trans (modular_projection_matrix_relation l _ _)) _)

abbrev finite_label_family : FiniteVariableFamily := (sym c (Moc_101.finite_family_of_curried_bounds A) n l 0).variable_condition_extend (M := Fin (n + 1)) (symmetric_space_element c (Moc_101.finite_family_of_curried_bounds A) n l 0)
  (fun i => i) (finite_place_height_1 c n).d

theorem label_family_configuration_relation : (finite_variable_family_1 c n l).labelled_configuration_relation (finite_label_family c n l) := by
  let ψ (z : ∀ v, (finite_variable_family_1 c n l).X v) : ∀ v, (sym c (Moc_101.finite_family_of_curried_bounds A) n l 0).X v :=
    Sum.rec (Sum.rec (fun b => Bool.rec (z (.inr (.inr none))) (z (.inl ())) b)
      fun p => z (.inr (.inl (.inr ⟨p.1, p.2⟩)))) fun _ => z (.inr (.inl (.inl ())))
  refine transfer_of_fiberwise_map (fun z => Sum.rec (ψ z) fun v => z (.inr (.inr (some v)))) ?_ (fun z => ?_) fun z _ => ?_
  · rintro ((((_ | _) | p) | v) | v) x₁ x₂ h
    · exact h (.inr (.inr none)) rfl
    · exact h (.inl ()) (zero_add _)
    · exact h (.inr (.inl (.inr ⟨p.1, p.2⟩))) rfl
    · exact h (.inr (.inl (.inl ()))) rfl
    · exact h (.inr (.inr (some v))) rfl
  · let i (o : Option (finite_place_height_1 c n).L) : Fin (n + 1) := z (.inr (.inr o))
    let g (α : Fin (n + 1) × (Fin (n + 1) → A)) : ℚ := (coordinate_valuation_transfer c n).T α fun v => z (.inr v)
    calc _ = ∑ β, ∑ α, exists_bounded_eliminant_of_invariant_family (β = α.2) * exists_bounded_eliminant_of_invariant_family (top (ψ z) = β) * g α :=
          sum_congr rfl fun β _ => sum_congr rfl fun α _ => congrArg (_ * · * _) (transfer_kernel_eq_indicator ..)
      _ = ∑ j, g (j, top (ψ z)) := by
          rw [sum_comm, Fintype.sum_prod_type]
          simp only [mul_assoc, sum_indicator_eq, sum_indicator_mul_eq]
      _ = g (i none, top (ψ z)) := Fintype.sum_eq_single _ fun j hj =>
          mul_eq_zero_of_left (indicator_of_not fun h => hj (h none).symm) _
      _ = _ := by
          refine Eq.symm ((ite_eq_indicator_mul _).trans (congrArg₂ (· * ·) (congrArg exists_bounded_eliminant_of_invariant_family (propext ?_)) (succ_above_approximation _)))
          exact ⟨fun h o => o.rec rfl h, fun h v => h (some v)⟩
  · refine ((sum_transfer_norm_eq_add ..).trans ((congrArg₂ (· + ·) (family_transfer_norm_eq_zero _) (Moc_101.extended_norm_restrict ..)).trans ((zero_add _).trans
      ((Moc_101.product_family_value ..).trans ((congrArg _ (Moc_101.product_norm_sum ..)).trans (Eq.symm ?_)))))).le
    exact (FiniteVariableFamily.extended_family_value ..).trans (norm_sum_bound_of_decomposition _)

variable {c} in
theorem symmetric_linear_forms_log_bound [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.inv_product_pos_and_le_inv_mul_pow ≤ R) :
    (row c n l).is_analytic_over_of_involution_preserving F + l * (n + 1) * Real.log (Fintype.card A) ≤
      (sym c (Moc_101.finite_family_of_curried_bounds A) n l 0).is_analytic_over_of_involution_preserving F + Real.pi * R * Real.log (n + 1) := by
  have h0 : 0 ≤ R := c.valuation_cover_nonneg.trans hR
  have h₁ := ((shifted_configuration_relation c n l).trans ((label_family_configuration_relation c n l).up _)).linear_forms_le_twice_bound F (reindexed_difference_ne_zero c n l hc)
  have h₂ := extension_linear_form_bound F (M := Fin (n + 1)) (sym c (Moc_101.finite_family_of_curried_bounds A) n l 0) (sym_nonzero n l 0 hc exists_nonzero_transfer_value)
    (symmetric_space_element c (Moc_101.finite_family_of_curried_bounds A) n l 0) (fun i => i) (finite_place_height_1 c n).d h0 (by
      rintro (v | ⟨p, v⟩)
      exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.norm_component_le_bound v).trans hR)])
  rw [FiniteVariableFamily.linear_forms_up, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at h₁
  rw [Fintype.card_fin, Nat.cast_succ] at h₂
  linarith

end Ari_102.FiniteConfigurations.FiniteEnumeration_1
